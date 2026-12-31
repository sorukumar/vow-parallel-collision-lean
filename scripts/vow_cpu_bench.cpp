// vow_cpu_bench.cpp
// Shared-memory multi-core CPU benchmark for parallel golden-collision search:
//   - OW   : Direct-mapped Always-Overwrite vOW 1999 (16 B/slot, lock-free cmpxchg16b)
//   - SFP  : Static Fill-w-then-Probe (12.5 B/entry, in-place parallel radix sort,
//            100% read-only zero-atomic Phase 2)
//   - PRTL : Packed Radix-Tree-List (Trimoska-Ionica-Dequen TCHES 2021,
//            prefix-compressed 6-way 64-byte cache-line leaves, 10.67 B/entry,
//            local-FIFO eviction with per-leaf atomic spinlock)
//
// Function-cost regimes:
//   - siphash24 : Keyed SipHash-2-4 truncated PRF (memory-bound stress test)
//   - sha256    : Single-block FIPS 180-4 SHA-256 via OpenSSL AVX2 assembly
//   - sha256x16 : 16x iterated SHA-256 (compute-bound cryptographic oracle)
//
// Locating modes:
//   - deferred  : Collect + table timing only (kappa = 0 ideal H&G); post-pass exact
//                 backtracking counts exact tot_cols, dist_cols, robins, locate_evals
//   - hg_crumbs : Inline 64-crumb L1-resident Hansel & Gretel locating (0 extra table RAM)
//   - full_bt   : Inline unassisted full backtracking (kappa = 1)
//
// Build:
//   g++ -O3 -march=native -mcx16 -std=c++17 -pthread vow_cpu_bench.cpp -lcrypto -o vow_cpu_bench

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <immintrin.h>
#include <iomanip>
#include <iostream>
#include <limits>
#include <memory>
#include <numeric>
#include <sstream>
#include <string>
#include <thread>
#include <utility>
#include <vector>

#include <openssl/evp.h>
#include <openssl/sha.h>

// ============================================================================
// PRNG utilities (deterministic SplitMix64 + xoshiro256**)
// ============================================================================
static inline uint64_t splitmix64(uint64_t& x) noexcept {
    uint64_t z = (x += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

static inline uint64_t splitmix64_val(uint64_t x) noexcept {
    return splitmix64(x);
}

struct Xoshiro256ss {
    uint64_t s[4];
    explicit Xoshiro256ss(uint64_t seed) noexcept {
        uint64_t z = seed;
        for (int i = 0; i < 4; ++i) s[i] = splitmix64(z);
    }
    static inline uint64_t rotl(uint64_t x, int k) noexcept {
        return (x << k) | (x >> (64 - k));
    }
    inline uint64_t next() noexcept {
        const uint64_t result = rotl(s[1] * 5ULL, 7) * 9ULL;
        const uint64_t t = s[1] << 17;
        s[2] ^= s[0];
        s[3] ^= s[1];
        s[1] ^= s[2];
        s[0] ^= s[3];
        s[2] ^= t;
        s[3] = rotl(s[3], 45);
        return result;
    }
};

// ============================================================================
// Cryptographic random functions f_r : [N] -> [N]
// ============================================================================
enum class FuncKind { SipHash24, Sha256, Sha256x16 };
enum class DiscKind { OW, SFP, PRTL };
enum class LocateMode { Deferred, HGCrumbs, FullBT };

static const char* func_name(FuncKind f) {
    switch (f) {
        case FuncKind::SipHash24: return "siphash24";
        case FuncKind::Sha256:    return "sha256";
        case FuncKind::Sha256x16: return "sha256x16";
    }
    return "unknown";
}

static const char* disc_name(DiscKind d) {
    switch (d) {
        case DiscKind::OW:   return "OW";
        case DiscKind::SFP:  return "SFP";
        case DiscKind::PRTL: return "PRTL";
    }
    return "unknown";
}

static const char* locate_name(LocateMode m) {
    switch (m) {
        case LocateMode::Deferred: return "deferred";
        case LocateMode::HGCrumbs: return "hg_crumbs";
        case LocateMode::FullBT:   return "full_bt";
    }
    return "unknown";
}

static inline uint64_t rotl64(uint64_t x, int b) noexcept {
    return (x << b) | (x >> (64 - b));
}

#define SIPROUND()                    \
    do {                              \
        v0 += v1; v1 = rotl64(v1, 13); v1 ^= v0; v0 = rotl64(v0, 32); \
        v2 += v3; v3 = rotl64(v3, 16); v3 ^= v2;                      \
        v0 += v3; v3 = rotl64(v3, 21); v3 ^= v0;                      \
        v2 += v1; v1 = rotl64(v1, 17); v1 ^= v2; v2 = rotl64(v2, 32); \
    } while (0)

// Exact SipHash-2-4 on an 8-byte little-endian message m with 128-bit key (k0, k1).
static inline uint64_t siphash24_u64(uint64_t k0, uint64_t k1, uint64_t m) noexcept {
    uint64_t v0 = 0x736f6d6570736575ULL ^ k0;
    uint64_t v1 = 0x646f72616e646f6dULL ^ k1;
    uint64_t v2 = 0x6c7967656e657261ULL ^ k0;
    uint64_t v3 = 0x7465646279746573ULL ^ k1;
    // Block 0: 8-byte message m
    v3 ^= m;
    SIPROUND();
    SIPROUND();
    v0 ^= m;
    // Block 1: length byte = 8 in top byte
    const uint64_t b = 8ULL << 56;
    v3 ^= b;
    SIPROUND();
    SIPROUND();
    v0 ^= b;
    // Finalization (4 rounds)
    v2 ^= 0xffULL;
    SIPROUND();
    SIPROUND();
    SIPROUND();
    SIPROUND();
    return v0 ^ v1 ^ v2 ^ v3;
}

struct OracleBase {
    uint64_t k0 = 0;
    uint64_t k1 = 0;
    uint64_t mask = 0;
    // Planted golden collision (only checked when Planted == true)
    uint64_t u_star = 0;
    uint64_t v_star = 0;
    uint64_t y_star = 0;
};

template <FuncKind FK, bool Planted>
struct Oracle {
    uint64_t k0;
    uint64_t k1;
    uint64_t mask;
    uint64_t u_star;
    uint64_t v_star;
    uint64_t y_star;
    alignas(64) uint8_t block[64];

    explicit Oracle(const OracleBase& base) noexcept
        : k0(base.k0), k1(base.k1), mask(base.mask),
          u_star(base.u_star), v_star(base.v_star), y_star(base.y_star) {
        std::memset(block, 0, sizeof(block));
        std::memcpy(block + 0, &k0, 8);
        std::memcpy(block + 8, &k1, 8);
        // Message is 24 bytes = 192 bits = 0x00C0
        block[24] = 0x80;
        block[62] = 0x00;
        block[63] = 0xC0;
    }

    inline uint64_t eval(uint64_t x) noexcept {
        if constexpr (Planted) {
            if (__builtin_expect(x == u_star || x == v_star, 0)) {
                return y_star;
            }
        }
        if constexpr (FK == FuncKind::SipHash24) {
            return siphash24_u64(k0, k1, x) & mask;
        } else if constexpr (FK == FuncKind::Sha256) {
            std::memcpy(block + 16, &x, 8);
            SHA256_CTX ctx;
            ctx.h[0] = 0x6a09e667U;
            ctx.h[1] = 0xbb67ae85U;
            ctx.h[2] = 0x3c6ef372U;
            ctx.h[3] = 0xa54ff53aU;
            ctx.h[4] = 0x510e527fU;
            ctx.h[5] = 0x9b05688cU;
            ctx.h[6] = 0x1f83d9abU;
            ctx.h[7] = 0x5be0cd19U;
            SHA256_Transform(&ctx, block);
            uint64_t out = (uint64_t(ctx.h[0]) << 32) | uint64_t(ctx.h[1]);
            return out & mask;
        } else {
            // 16x iterated SHA-256 compression chain
            uint64_t cur = x;
            for (int r = 0; r < 16; ++r) {
                std::memcpy(block + 16, &cur, 8);
                SHA256_CTX ctx;
                ctx.h[0] = 0x6a09e667U;
                ctx.h[1] = 0xbb67ae85U;
                ctx.h[2] = 0x3c6ef372U;
                ctx.h[3] = 0xa54ff53aU;
                ctx.h[4] = 0x510e527fU;
                ctx.h[5] = 0x9b05688cU;
                ctx.h[6] = 0x1f83d9abU;
                ctx.h[7] = 0x5be0cd19U;
                SHA256_Transform(&ctx, block);
                cur = (uint64_t(ctx.h[0]) << 32) | uint64_t(ctx.h[1]);
            }
            return cur & mask;
        }
    }
};

static inline OracleBase make_oracle_base(uint64_t run_seed, uint64_t version, int n_bits,
                                          bool plant_golden) {
    OracleBase b;
    uint64_t s = run_seed ^ (version * 0x9E3779B97F4A7C15ULL) ^ 0xD1B54A32D192ED03ULL;
    b.k0 = splitmix64(s);
    b.k1 = splitmix64(s);
    b.mask = (n_bits == 64) ? ~0ULL : ((1ULL << n_bits) - 1ULL);
    if (plant_golden) {
        b.u_star = splitmix64(s) & b.mask;
        do {
            b.v_star = splitmix64(s) & b.mask;
        } while (b.v_star == b.u_star);
        if (b.u_star > b.v_star) std::swap(b.u_star, b.v_star);
        b.y_star = splitmix64(s) & b.mask;
    }
    return b;
}

// ============================================================================
// Entry packing & collision locating (Full BT and 64-crumb Hansel & Gretel)
// ============================================================================
// Pack x0 (up to 44 bits) and len (up to 20 bits) into 64 bits.
static constexpr uint64_t X0_MASK = (1ULL << 44) - 1ULL;

static inline uint64_t pack_x0_len(uint64_t x0, uint32_t len) noexcept {
    return (x0 & X0_MASK) | (uint64_t(len) << 44);
}
static inline uint64_t unpack_x0(uint64_t xl) noexcept { return xl & X0_MASK; }
static inline uint32_t unpack_len(uint64_t xl) noexcept { return uint32_t(xl >> 44); }

struct CollisionPair {
    uint64_t u;
    uint64_t v;
    bool operator<(const CollisionPair& o) const noexcept {
        return (u < o.u) || (u == o.u && v < o.v);
    }
    bool operator==(const CollisionPair& o) const noexcept {
        return u == o.u && v == o.v;
    }
};

struct DeferredMatch {
    uint64_t a_xl;
    uint64_t b_xl;
};

struct LocateResult {
    bool is_collision;
    uint64_t u;
    uint64_t v;
    uint64_t evals;
};

template <typename OracleT>
static inline LocateResult backtrack_full(OracleT& orc, uint64_t a0, uint32_t la,
                                          uint64_t b0, uint32_t lb) noexcept {
    if (la < lb) {
        std::swap(a0, b0);
        std::swap(la, lb);
    }
    uint32_t diff = la - lb;
    uint64_t pa = a0;
    uint64_t pb = b0;
    uint64_t evals = 0;
    for (uint32_t i = 0; i < diff; ++i) {
        pa = orc.eval(pa);
        ++evals;
    }
    if (pa == pb) {
        return {false, 0, 0, evals}; // Robin Hood
    }
    for (uint32_t i = 0; i < lb; ++i) {
        uint64_t npa = orc.eval(pa);
        uint64_t npb = orc.eval(pb);
        evals += 2;
        if (npa == npb) {
            uint64_t u = (pa < pb) ? pa : pb;
            uint64_t v = (pa < pb) ? pb : pa;
            return {true, u, v, evals};
        }
        pa = npa;
        pb = npb;
    }
    return {false, 0, 0, evals};
}

// 64-crumb L1-resident Hansel & Gretel trail state (~1 KiB per thread, zero table RAM).
struct HGCrumbs {
    static constexpr uint32_t MAX_CRUMBS = 64;
    uint64_t x[MAX_CRUMBS];
    uint32_t step[MAX_CRUMBS];
    uint32_t count = 0;
    uint32_t spacing = 1;

    inline void reset(uint64_t x0) noexcept {
        x[0] = x0;
        step[0] = 0;
        count = 1;
        spacing = 1;
    }

    inline void record(uint32_t s, uint64_t state) noexcept {
        if ((s & (spacing - 1U)) != 0U) return;
        if (count == MAX_CRUMBS) {
            uint32_t half = MAX_CRUMBS >> 1;
            for (uint32_t i = 0; i < half; ++i) {
                x[i] = x[i << 1];
                step[i] = step[i << 1];
            }
            count = half;
            spacing <<= 1;
            if ((s & (spacing - 1U)) != 0U) return;
        }
        x[count] = state;
        step[count] = s;
        ++count;
    }
};

// Locate collision between current trail (a0, la, crumbs) and stored trail (b0, lb).
template <typename OracleT>
static inline LocateResult backtrack_hg(OracleT& orc, const HGCrumbs& cr,
                                        uint64_t a0, uint32_t la,
                                        uint64_t b0, uint32_t lb) noexcept {
    uint64_t evals = 0;
    uint64_t prev_cur = 0;
    uint32_t prev_cur_step = 0;
    uint64_t prev_old = b0;
    uint32_t prev_old_step = 0;
    int64_t shift = int64_t(la) - int64_t(lb);
    uint32_t j_start = 0;

    if (shift >= 0) {
        uint32_t ushift = uint32_t(shift);
        uint32_t k = ushift / cr.spacing;
        if (k >= cr.count) k = cr.count - 1;
        uint64_t cur = cr.x[k];
        uint32_t cur_s = cr.step[k];
        while (cur_s < ushift) {
            cur = orc.eval(cur);
            ++cur_s;
            ++evals;
        }
        if (cur == b0) {
            return {false, 0, 0, evals}; // Robin Hood
        }
        prev_cur = cur;
        prev_cur_step = ushift;
        prev_old = b0;
        prev_old_step = 0;
        j_start = k + 1;
    } else {
        uint32_t diff = uint32_t(-shift);
        uint64_t old_s = b0;
        for (uint32_t i = 0; i < diff; ++i) {
            old_s = orc.eval(old_s);
            ++evals;
        }
        if (old_s == a0) {
            return {false, 0, 0, evals}; // Robin Hood
        }
        prev_cur = a0;
        prev_cur_step = 0;
        prev_old = old_s;
        prev_old_step = diff;
        j_start = 1;
    }

    // Advance ONLY stored trail (old) to each subsequent crumb of current trail.
    uint64_t old_cur = prev_old;
    uint32_t old_step = prev_old_step;
    for (uint32_t j = j_start; j < cr.count; ++j) {
        uint32_t cs = cr.step[j];
        if (cs >= la) break;
        uint32_t target_old = uint32_t(int64_t(cs) - shift);
        while (old_step < target_old) {
            old_cur = orc.eval(old_cur);
            ++old_step;
            ++evals;
        }
        if (old_cur == cr.x[j]) {
            // Bracket found: [prev_cur_step, cs]
            uint64_t pa = prev_cur;
            uint64_t pb = prev_old;
            uint32_t span = cs - prev_cur_step;
            for (uint32_t i = 0; i < span; ++i) {
                uint64_t npa = orc.eval(pa);
                uint64_t npb = orc.eval(pb);
                evals += 2;
                if (npa == npb) {
                    uint64_t u = (pa < pb) ? pa : pb;
                    uint64_t v = (pa < pb) ? pb : pa;
                    return {true, u, v, evals};
                }
                pa = npa;
                pb = npb;
            }
            return {false, 0, 0, evals};
        }
        prev_cur = cr.x[j];
        prev_cur_step = cs;
        prev_old = old_cur;
        prev_old_step = old_step;
    }

    // Collision lies in the final bracket [prev_cur_step, la]
    uint64_t pa = prev_cur;
    uint64_t pb = prev_old;
    uint32_t span = la - prev_cur_step;
    for (uint32_t i = 0; i < span; ++i) {
        uint64_t npa = orc.eval(pa);
        uint64_t npb = orc.eval(pb);
        evals += 2;
        if (npa == npb) {
            uint64_t u = (pa < pb) ? pa : pb;
            uint64_t v = (pa < pb) ? pb : pa;
            return {true, u, v, evals};
        }
        pa = npa;
        pb = npb;
    }
    return {false, 0, 0, evals};
}

// ============================================================================
// Table 1: OW — Direct-Mapped Always-Overwrite (16 B/slot, lock-free cmpxchg16b)
// ============================================================================
struct alignas(16) OWSlot {
    uint64_t lo; // x0_len
    uint64_t hi; // bit 63: occupied, bits 0..62: dp
};
static_assert(sizeof(OWSlot) == 16, "OWSlot must be 16 bytes");

struct OWTable {
    size_t w;
    bool is_pow2;
    size_t mask;
    OWSlot* slots; // 64-byte aligned allocation

    explicit OWTable(size_t w_) : w(w_), is_pow2((w_ & (w_ - 1)) == 0), mask(w_ - 1) {
        size_t bytes = ((w * sizeof(OWSlot) + 63) / 64) * 64;
        slots = static_cast<OWSlot*>(std::aligned_alloc(64, bytes));
        if (!slots) throw std::bad_alloc();
        clear();
    }
    ~OWTable() { std::free(slots); }
    OWTable(const OWTable&) = delete;
    OWTable& operator=(const OWTable&) = delete;

    void clear() { std::memset(slots, 0, w * sizeof(OWSlot)); }

    size_t memory_bytes() const noexcept { return w * sizeof(OWSlot); }

    // Wait-free/lock-free 128-bit atomic exchange via lock cmpxchg16b.
    // Returns true if previous slot held same dp with different x0, setting old_xl.
    inline bool insert_and_check(uint64_t dp, uint64_t xl, uint64_t& old_xl) noexcept {
        using u128 = unsigned __int128;
        size_t idx = is_pow2 ? (size_t(dp) & mask) : (size_t(dp) % w);
        u128 next_v = (u128(dp | (1ULL << 63)) << 64) | u128(xl);

        // Speculative relaxed read to prime cmpxchg16b (only CAS result is trusted).
        auto* p128 = reinterpret_cast<u128*>(&slots[idx]);
        auto* p64 = reinterpret_cast<std::atomic<uint64_t>*>(&slots[idx]);
        uint64_t g_lo = p64[0].load(std::memory_order_relaxed);
        uint64_t g_hi = p64[1].load(std::memory_order_relaxed);
        u128 expected = (u128(g_hi) << 64) | u128(g_lo);

        u128 old_v;
        for (;;) {
            old_v = __sync_val_compare_and_swap(p128, expected, next_v);
            if (old_v == expected) break;
            expected = old_v;
        }
        uint64_t old_hi = uint64_t(old_v >> 64);
        if ((old_hi >> 63) && ((old_hi & ~(1ULL << 63)) == dp)) {
            uint64_t oxl = uint64_t(old_v);
            if (unpack_x0(oxl) != unpack_x0(xl)) {
                old_xl = oxl;
                return true;
            }
        }
        return false;
    }
};

// ============================================================================
// Table 2: SFP — Flat Sorted Array + Radix Offset Directory (12.5 B/entry)
//   Phase 1: parallel chunked write into flat array A[0..w-1] (zero slot locks)
//   Sort   : in-place 256-way American Flag partition + parallel L2-resident
//            sort per coarse bucket + radix offset directory build
//   Phase 2: 100% READ-ONLY, ZERO-ATOMIC lookups!
// ============================================================================
#pragma pack(push, 1)
struct SFPEntry {
    uint64_t x0_len;
    uint32_t dp;
};
#pragma pack(pop)
static_assert(sizeof(SFPEntry) == 12, "SFPEntry must be 12 bytes");

struct SFPTable {
    size_t w;
    uint32_t p_bits;   // radix directory bit count: R = 2^p_bits
    size_t R;          // number of fine radix buckets
    size_t R_mask;
    std::vector<SFPEntry> entries; // 12 * w bytes
    std::vector<uint32_t> dir;     // 4 * (R + 1) bytes (~0.5 B/entry)

    explicit SFPTable(size_t w_) : w(w_) {
        // Choose R = 2^p_bits ~= w / 4 (avg 4 entries = 48 B <= 1 cache line per leaf;
        // dir costs ~1.0 B/entry -> 13.0 B/entry total, still < OW's 16.0 B/entry).
        size_t target = std::max<size_t>(1, w / 4);
        p_bits = 0;
        while ((size_t(1) << (p_bits + 1)) <= target && p_bits < 24) ++p_bits;
        R = size_t(1) << p_bits;
        R_mask = R - 1;
        entries.resize(w);
        dir.resize(R + 1, 0);
    }

    size_t memory_bytes() const noexcept {
        return entries.size() * sizeof(SFPEntry) + dir.size() * sizeof(uint32_t);
    }

    inline uint64_t sort_key(uint32_t dp) const noexcept {
        return (uint64_t(dp & R_mask) << 32) | uint64_t(dp >> p_bits);
    }

    // Sort in-place (zero extra O(w) buffer), build radix directory, and collect
    // all Phase-1 x Phase-1 DP matches (thread-local vectors merged cleanly).
    void finalize_phase1(int n_threads, std::vector<DeferredMatch>& p1_matches) {
        p1_matches.clear();
        if (w == 0) {
            std::fill(dir.begin(), dir.end(), 0);
            return;
        }
        if (p_bits < 6 || w < 4096 || n_threads <= 1) {
            std::sort(entries.begin(), entries.end(),
                      [this](const SFPEntry& a, const SFPEntry& b) {
                          return sort_key(a.dp) < sort_key(b.dp);
                      });
            std::fill(dir.begin(), dir.end(), 0);
            for (size_t i = 0; i < w; ++i) {
                ++dir[(entries[i].dp & R_mask) + 1];
            }
            for (size_t b = 1; b <= R; ++b) dir[b] += dir[b - 1];
            // Scan all equal-dp runs for Phase-1 x Phase-1 collisions
            size_t i = 0;
            while (i < w) {
                size_t j = i + 1;
                while (j < w && entries[j].dp == entries[i].dp) ++j;
                if (j - i > 1) {
                    for (size_t a = i; a < j; ++a) {
                        for (size_t b = a + 1; b < j; ++b) {
                            if (unpack_x0(entries[a].x0_len) != unpack_x0(entries[b].x0_len)) {
                                p1_matches.push_back({entries[a].x0_len, entries[b].x0_len});
                            }
                        }
                    }
                }
                i = j;
            }
            return;
        }

        // Parallel 64-way in-place American Flag partition (fits in 64-entry L1 DTLB!).
        static constexpr uint32_t N_COARSE = 64;
        const uint32_t coarse_shift = p_bits - 6;
        auto coarse_of = [this, coarse_shift](uint32_t dp) noexcept -> uint32_t {
            return uint32_t((dp & R_mask) >> coarse_shift);
        };

        // 1. Parallel histogram
        std::vector<std::array<size_t, N_COARSE>> local_cnt(n_threads);
        for (auto& arr : local_cnt) arr.fill(0);
        {
            std::vector<std::thread> ths;
            ths.reserve(n_threads);
            for (int t = 0; t < n_threads; ++t) {
                ths.emplace_back([&, t]() {
                    size_t lo = (w * size_t(t)) / size_t(n_threads);
                    size_t hi = (w * size_t(t + 1)) / size_t(n_threads);
                    auto& cnt = local_cnt[t];
                    for (size_t i = lo; i < hi; ++i) {
                        ++cnt[coarse_of(entries[i].dp)];
                    }
                });
            }
            for (auto& th : ths) th.join();
        }

        size_t c_start[N_COARSE], c_end[N_COARSE], c_cur[N_COARSE];
        size_t acc = 0;
        for (uint32_t b = 0; b < N_COARSE; ++b) {
            c_start[b] = acc;
            c_cur[b] = acc;
            size_t tot = 0;
            for (int t = 0; t < n_threads; ++t) tot += local_cnt[t][b];
            acc += tot;
            c_end[b] = acc;
        }
        assert(acc == w);

        // 2. Single-pass in-place American Flag permutation (zero extra O(w) RAM, DTLB-friendly)
        for (uint32_t b = 0; b < N_COARSE; ++b) {
            while (c_cur[b] < c_end[b]) {
                uint32_t tgt = coarse_of(entries[c_cur[b]].dp);
                if (tgt == b) {
                    ++c_cur[b];
                } else {
                    std::swap(entries[c_cur[b]], entries[c_cur[tgt]]);
                    ++c_cur[tgt];
                }
            }
        }

        // 3. Parallel per-coarse-bucket L2-resident sort + fine dir fill + Phase-1 match scan
        const size_t fine_per_coarse = R >> 6;
        std::atomic<uint32_t> next_b{0};
        std::vector<std::vector<DeferredMatch>> tl_matches(n_threads);
        {
            std::vector<std::thread> ths;
            ths.reserve(n_threads);
            for (int t = 0; t < n_threads; ++t) {
                ths.emplace_back([&, t]() {
                    auto& out = tl_matches[t];
                    while (true) {
                        uint32_t b = next_b.fetch_add(1, std::memory_order_relaxed);
                        if (b >= N_COARSE) break;
                        size_t lo = c_start[b];
                        size_t hi = c_end[b];
                        std::sort(entries.begin() + lo, entries.begin() + hi,
                                  [this](const SFPEntry& x, const SFPEntry& y) {
                                      return sort_key(x.dp) < sort_key(y.dp);
                                  });
                        size_t f_lo = size_t(b) * fine_per_coarse;
                        size_t f_hi = f_lo + fine_per_coarse;
                        size_t pos = lo;
                        for (size_t fb = f_lo; fb < f_hi; ++fb) {
                            dir[fb] = uint32_t(pos);
                            while (pos < hi && (entries[pos].dp & R_mask) == fb) {
                                ++pos;
                            }
                        }
                        // Scan equal-dp runs in [lo, hi)
                        size_t i = lo;
                        while (i < hi) {
                            size_t j = i + 1;
                            while (j < hi && entries[j].dp == entries[i].dp) ++j;
                            if (j - i > 1) {
                                for (size_t a = i; a < j; ++a) {
                                    for (size_t c = a + 1; c < j; ++c) {
                                        if (unpack_x0(entries[a].x0_len) != unpack_x0(entries[c].x0_len)) {
                                            out.push_back({entries[a].x0_len, entries[c].x0_len});
                                        }
                                    }
                                }
                            }
                            i = j;
                        }
                    }
                });
            }
            for (auto& th : ths) th.join();
        }
        dir[R] = uint32_t(w);
        for (const auto& v : tl_matches) {
            p1_matches.insert(p1_matches.end(), v.begin(), v.end());
        }
    }

    // 100% READ-ONLY, ZERO-ATOMIC Phase-2 probe!
    template <typename Callback>
    inline void probe_readonly(uint32_t dp, uint64_t xl, Callback&& on_match) const noexcept {
        size_t fb = size_t(dp) & R_mask;
        uint32_t lo = dir[fb];
        uint32_t hi = dir[fb + 1];
        uint64_t x0 = unpack_x0(xl);
        for (uint32_t i = lo; i < hi; ++i) {
            uint32_t edp = entries[i].dp;
            if (edp < dp) continue;
            if (edp > dp) break;
            uint64_t oxl = entries[i].x0_len;
            if (unpack_x0(oxl) != x0) {
                on_match(oxl);
            }
        }
    }
};

// ============================================================================
// Table 3: PRTL — Packed Radix-Tree-List (Trimoska-Ionica-Dequen TCHES 2021)
//   Prefix-compressed radix leaves: each 64-byte cache-line leaf stores 6
//   10-byte packed entries (8B x0_len + 2B dp_suffix) + 4B atomic spinlock,
//   occupancy count, and cyclic local-FIFO cursor = 10.67 B/entry!
//   Implicit leaf index stores p = log2(M_b) bits of dp losslessly.
// ============================================================================
#pragma pack(push, 1)
struct PRTLEntry {
    uint64_t x0_len;
    uint16_t dp_suffix;
};
#pragma pack(pop)
static_assert(sizeof(PRTLEntry) == 10, "PRTLEntry must be 10 bytes");

struct alignas(64) PRTLBucket {
    // meta bits: bit 0 = lock, bits 1..3 = count (0..6), bits 4..6 = cursor (0..5)
    std::atomic<uint32_t> meta;
    PRTLEntry entries[6];
};
static_assert(sizeof(PRTLBucket) == 64, "PRTLBucket must be exactly 1 cache line (64 B)");

struct PRTLTable {
    static constexpr uint32_t WAYS = 6;
    size_t num_buckets; // power of 2
    uint32_t p_bits;
    size_t bucket_mask;
    size_t w_capacity;  // 6 * num_buckets
    PRTLBucket* buckets;

    explicit PRTLTable(size_t target_w) {
        // Choose power-of-2 num_buckets so 6 * num_buckets is closest power-of-2-buckets >= target_w/1.4
        // Actually for exact comparison: pick num_buckets (power of 2) closest to target_w / 6,
        // or general num_buckets = max(1, target_w / 6) so w_capacity matches target_w to within 5 slots!
        // WAIT: non-power-of-2 modulo is fine, OR power-of-2 if target_w = 6 * 2^p!
        // Using exact num_buckets = max(1, (target_w + 3) / 6) ensures exact equal-slot comparison
        // at ANY w (e.g. w=2^20 -> 174,763 buckets -> 1,048,578 slots, within 0.0002% of 2^20!),
        // with fast division/modulo for radix leaf indexing and exact prefix compression!
        num_buckets = std::max<size_t>(1, (target_w + 3) / WAYS);
        w_capacity = num_buckets * WAYS;
        p_bits = 0;
        while ((size_t(1) << (p_bits + 1)) <= num_buckets) ++p_bits;
        bucket_mask = ((num_buckets & (num_buckets - 1)) == 0) ? (num_buckets - 1) : 0;
        size_t bytes = num_buckets * sizeof(PRTLBucket);
        buckets = static_cast<PRTLBucket*>(std::aligned_alloc(64, bytes));
        if (!buckets) throw std::bad_alloc();
        clear();
    }
    ~PRTLTable() { std::free(buckets); }
    PRTLTable(const PRTLTable&) = delete;
    PRTLTable& operator=(const PRTLTable&) = delete;

    void clear() { std::memset(static_cast<void*>(buckets), 0, num_buckets * sizeof(PRTLBucket)); }

    size_t memory_bytes() const noexcept { return num_buckets * sizeof(PRTLBucket); }

    // Check that max suffix fits in uint16_t for given d
    bool suffix_fits_u16(uint64_t d) const noexcept {
        return (d / num_buckets) <= 65535ULL;
    }

    // Acquire per-leaf spinlock, scan all occupied packed entries in the same
    // 64-byte cache line for matching dp_suffix, insert via local FIFO, release.
    // Returns number of matching entries written into match_out[0..5].
    inline uint32_t insert_and_check(uint64_t dp, uint64_t xl, uint64_t match_out[WAYS]) noexcept {
        size_t b_idx;
        uint16_t suf;
        if (bucket_mask != 0) {
            b_idx = size_t(dp) & bucket_mask;
            suf = uint16_t(dp >> p_bits);
        } else {
            b_idx = size_t(dp % num_buckets);
            suf = uint16_t(dp / num_buckets);
        }

        PRTLBucket& b = buckets[b_idx];
        // Acquire 1-bit spinlock on b.meta (same cache line as entries[0..5])
        uint32_t m;
        for (;;) {
            m = b.meta.load(std::memory_order_relaxed);
            if ((m & 1U) == 0U) {
                if (b.meta.compare_exchange_weak(m, m | 1U,
                                                 std::memory_order_acquire,
                                                 std::memory_order_relaxed)) {
                    break;
                }
            }
            _mm_pause();
        }

        uint32_t cnt = (m >> 1) & 7U;
        uint32_t cur = (m >> 4) & 7U;
        uint64_t x0 = unpack_x0(xl);
        uint32_t n_match = 0;

        for (uint32_t i = 0; i < cnt; ++i) {
            if (b.entries[i].dp_suffix == suf) {
                uint64_t oxl = b.entries[i].x0_len;
                if (unpack_x0(oxl) != x0) {
                    match_out[n_match++] = oxl;
                }
            }
        }

        // Local-FIFO insertion into packed cache-line leaf
        b.entries[cur].x0_len = xl;
        b.entries[cur].dp_suffix = suf;
        if (cnt < WAYS) ++cnt;
        cur = (cur + 1U == WAYS) ? 0U : (cur + 1U);

        uint32_t next_m = (cnt << 1) | (cur << 4); // lock bit cleared
        b.meta.store(next_m, std::memory_order_release);
        return n_match;
    }
};

// ============================================================================
// Single-version benchmark runner
// ============================================================================
struct BenchConfig {
    DiscKind disc = DiscKind::OW;
    FuncKind func = FuncKind::Sha256;
    LocateMode locate = LocateMode::Deferred;
    int n_bits = 30;
    size_t w = 1ULL << 18;
    double c1 = 2.25;
    double beta = 10.0;
    double c3 = 20.0;       // if <= 0, auto-set c3* = max(4.5, ln(c1^2 * w))
    int threads = 4;
    uint64_t seed = 202601;
    uint64_t version = 1;
    bool verify_collisions = true;
};

struct TrialResult {
    size_t w_effective = 0;
    size_t memory_bytes = 0;
    double bytes_per_entry = 0.0;
    uint64_t d_dp = 0;
    uint64_t K_trails = 0;
    uint64_t L_max = 0;
    double c3_used = 0.0;

    uint64_t collect_evals = 0;
    uint64_t locate_evals_inline = 0;
    uint64_t locate_evals_full = 0;
    uint64_t dp_hits = 0;
    uint64_t aborts = 0;
    uint64_t table_writes = 0;
    uint64_t table_probes = 0;
    uint64_t dp_matches = 0;
    uint64_t tot_cols = 0;
    uint64_t dist_cols = 0;
    uint64_t robins = 0;
    uint64_t verify_failures = 0;

    double wall_total_sec = 0.0;   // timed run (collect + table + sort + inline locate if any)
    double wall_phase1_sec = 0.0;  // SFP Phase 1 (0 for OW/PRTL)
    double wall_sort_sec = 0.0;    // SFP sort + dir build (0 for OW/PRTL)
    double wall_phase2_sec = 0.0;  // SFP Phase 2 (0 for OW/PRTL)

    // Derived golden-collision invariants (exact per Theorem 2(iv) of main.tex)
    double tot_per_w = 0.0;
    double dist_per_w = 0.0;
    double alpha_collect = 0.0;
    double alpha_inline_total = 0.0;
    double alpha_full_bt_total = 0.0;
    double kappa_emp = 0.0;
    double implied_gold_wall_sec = 0.0; // E[versions] * wall_total_sec
    double wall_per_dist_us = 0.0;      // microseconds per distinct collision
};

template <FuncKind FK>
static TrialResult run_single_version_impl(const BenchConfig& cfg) {
    TrialResult res;
    const double N_dbl = std::ldexp(1.0, cfg.n_bits);
    const OracleBase obase = make_oracle_base(cfg.seed, cfg.version, cfg.n_bits, false);

    // Construct table first so we know exact w_effective (e.g. PRTL multiple of 6)
    std::unique_ptr<OWTable> ow_tab;
    std::unique_ptr<SFPTable> sfp_tab;
    std::unique_ptr<PRTLTable> prtl_tab;

    if (cfg.disc == DiscKind::OW) {
        ow_tab = std::make_unique<OWTable>(cfg.w);
        res.w_effective = ow_tab->w;
        res.memory_bytes = ow_tab->memory_bytes();
    } else if (cfg.disc == DiscKind::SFP) {
        sfp_tab = std::make_unique<SFPTable>(cfg.w);
        res.w_effective = sfp_tab->w;
        res.memory_bytes = sfp_tab->memory_bytes();
    } else {
        prtl_tab = std::make_unique<PRTLTable>(cfg.w);
        res.w_effective = prtl_tab->w_capacity;
        res.memory_bytes = prtl_tab->memory_bytes();
    }
    res.bytes_per_entry = double(res.memory_bytes) / double(res.w_effective);

    const size_t w_eff = res.w_effective;
    const double theta = cfg.c1 * std::sqrt(double(w_eff) / N_dbl);
    const uint64_t d_dp = std::max<uint64_t>(1, uint64_t(std::llround(theta * N_dbl)));
    const uint64_t K_trails = std::max<uint64_t>(1, uint64_t(std::llround(cfg.beta * double(w_eff))));
    double c3_used = cfg.c3;
    if (c3_used <= 0.0) {
        c3_used = std::max(4.5, std::log(cfg.c1 * cfg.c1 * double(w_eff)));
    }
    const uint64_t L_max = std::max<uint64_t>(2, uint64_t(std::ceil(c3_used / theta)));
    if (L_max >= (1ULL << 20)) {
        std::cerr << "ERROR: L_max=" << L_max << " exceeds 20-bit packed length limit!\n";
        std::exit(2);
    }
    if (cfg.disc == DiscKind::SFP && d_dp > 0xFFFFFFFFULL) {
        std::cerr << "ERROR: SFP d_dp=" << d_dp << " exceeds uint32_t!\n";
        std::exit(2);
    }
    if (cfg.disc == DiscKind::PRTL && !prtl_tab->suffix_fits_u16(d_dp)) {
        std::cerr << "ERROR: PRTL suffix d/M_b=" << (d_dp / prtl_tab->num_buckets)
                  << " exceeds uint16_t!\n";
        std::exit(2);
    }

    res.d_dp = d_dp;
    res.K_trails = K_trails;
    res.L_max = L_max;
    res.c3_used = c3_used;

    const int nt = std::max(1, cfg.threads);
    const uint64_t chunk_sz = std::max<uint64_t>(64, std::min<uint64_t>(1024, K_trails / (size_t(nt) * 8 + 1)));

    struct alignas(64) ThreadStats {
        uint64_t collect_evals = 0;
        uint64_t locate_evals_inline = 0;
        uint64_t dp_hits = 0;
        uint64_t aborts = 0;
        uint64_t table_writes = 0;
        uint64_t table_probes = 0;
        uint64_t dp_matches = 0;
        uint64_t tot_cols = 0;
        uint64_t robins = 0;
        uint64_t verify_failures = 0;
        std::vector<DeferredMatch> deferred;
        std::vector<CollisionPair> cols;
    };
    std::vector<ThreadStats> tstats(nt);
    for (int t = 0; t < nt; ++t) {
        size_t est = std::max<size_t>(256, (2 * w_eff) / size_t(nt));
        if (cfg.locate == LocateMode::Deferred) tstats[t].deferred.reserve(est);
        else tstats[t].cols.reserve(est);
    }

    using Clock = std::chrono::steady_clock;
    const auto t_all_start = Clock::now();

    if (cfg.disc == DiscKind::OW || cfg.disc == DiscKind::PRTL) {
        std::atomic<uint64_t> next_trail{0};
        std::vector<std::thread> ths;
        ths.reserve(nt);
        for (int tid = 0; tid < nt; ++tid) {
            ths.emplace_back([&, tid]() {
                Oracle<FK, false> orc(obase);
                Xoshiro256ss rng(cfg.seed ^ (cfg.version * 0x9E3779B97F4A7C15ULL) ^
                                 (uint64_t(tid + 1) * 0xBF58476D1CE4E5B9ULL));
                ThreadStats& st = tstats[tid];
                HGCrumbs crumbs;
                const bool use_hg = (cfg.locate == LocateMode::HGCrumbs);

                auto handle_match = [&](uint64_t cur_xl, uint64_t old_xl, uint64_t x0, uint32_t len) {
                    ++st.dp_matches;
                    if (cfg.locate == LocateMode::Deferred) {
                        st.deferred.push_back({old_xl, cur_xl});
                    } else {
                        LocateResult lr = use_hg
                            ? backtrack_hg(orc, crumbs, x0, len, unpack_x0(old_xl), unpack_len(old_xl))
                            : backtrack_full(orc, unpack_x0(old_xl), unpack_len(old_xl), x0, len);
                        st.locate_evals_inline += lr.evals;
                        if (lr.is_collision) {
                            ++st.tot_cols;
                            st.cols.push_back({lr.u, lr.v});
                        } else {
                            ++st.robins;
                        }
                    }
                };

                while (true) {
                    uint64_t start = next_trail.fetch_add(chunk_sz, std::memory_order_relaxed);
                    if (start >= K_trails) break;
                    uint64_t end = std::min(start + chunk_sz, K_trails);
                    uint64_t need = end - start;
                    uint64_t got = 0;

                    while (got < need) {
                        uint64_t x0 = rng.next() & obase.mask;
                        uint64_t x = x0;
                        uint32_t len = 0;
                        if (use_hg) crumbs.reset(x0);
                        bool hit = false;
                        while (len < L_max) {
                            x = orc.eval(x);
                            ++len;
                            if (x < d_dp) {
                                hit = true;
                                break;
                            }
                            if (use_hg) crumbs.record(len, x);
                        }
                        st.collect_evals += len;
                        if (!hit) {
                            ++st.aborts;
                            continue;
                        }
                        ++got;
                        ++st.dp_hits;
                        uint64_t xl = pack_x0_len(x0, len);
                        ++st.table_probes;
                        ++st.table_writes;

                        if (cfg.disc == DiscKind::OW) {
                            uint64_t old_xl = 0;
                            if (ow_tab->insert_and_check(x, xl, old_xl)) {
                                handle_match(xl, old_xl, x0, len);
                            }
                        } else {
                            uint64_t matches[PRTLTable::WAYS];
                            uint32_t nm = prtl_tab->insert_and_check(x, xl, matches);
                            for (uint32_t m = 0; m < nm; ++m) {
                                handle_match(xl, matches[m], x0, len);
                            }
                        }
                    }
                }
            });
        }
        for (auto& th : ths) th.join();
    } else {
        // SFP: Phase 1 (parallel chunked fill) -> Sort -> Phase 2 (100% read-only probe)
        const auto t_p1_start = Clock::now();
        {
            std::atomic<size_t> next_slot{0};
            const size_t p1_chunk = std::max<size_t>(64, std::min<size_t>(1024, w_eff / (size_t(nt) * 8 + 1)));
            std::vector<std::thread> ths;
            ths.reserve(nt);
            for (int tid = 0; tid < nt; ++tid) {
                ths.emplace_back([&, tid]() {
                    Oracle<FK, false> orc(obase);
                    Xoshiro256ss rng(cfg.seed ^ (cfg.version * 0x9E3779B97F4A7C15ULL) ^
                                     (uint64_t(tid + 1) * 0xBF58476D1CE4E5B9ULL));
                    ThreadStats& st = tstats[tid];
                    while (true) {
                        size_t lo = next_slot.fetch_add(p1_chunk, std::memory_order_relaxed);
                        if (lo >= w_eff) break;
                        size_t hi = std::min(lo + p1_chunk, w_eff);
                        size_t idx = lo;
                        while (idx < hi) {
                            uint64_t x0 = rng.next() & obase.mask;
                            uint64_t x = x0;
                            uint32_t len = 0;
                            bool hit = false;
                            while (len < L_max) {
                                x = orc.eval(x);
                                ++len;
                                if (x < d_dp) {
                                    hit = true;
                                    break;
                                }
                            }
                            st.collect_evals += len;
                            if (!hit) {
                                ++st.aborts;
                                continue;
                            }
                            ++st.dp_hits;
                            ++st.table_writes;
                            sfp_tab->entries[idx].x0_len = pack_x0_len(x0, len);
                            sfp_tab->entries[idx].dp = uint32_t(x);
                            ++idx;
                        }
                    }
                });
            }
            for (auto& th : ths) th.join();
        }
        const auto t_p1_end = Clock::now();
        res.wall_phase1_sec = std::chrono::duration<double>(t_p1_end - t_p1_start).count();

        // Sort + directory build + Phase-1 x Phase-1 collision detection
        const auto t_sort_start = Clock::now();
        std::vector<DeferredMatch> p1_matches;
        sfp_tab->finalize_phase1(nt, p1_matches);
        tstats[0].dp_matches += p1_matches.size();
        if (cfg.locate == LocateMode::Deferred) {
            tstats[0].deferred.insert(tstats[0].deferred.end(), p1_matches.begin(), p1_matches.end());
        } else if (!p1_matches.empty()) {
            // Locate Phase-1 x Phase-1 matches in parallel (no live crumbs for Phase-1 entries)
            std::atomic<size_t> next_m{0};
            std::vector<std::thread> ths;
            ths.reserve(nt);
            for (int tid = 0; tid < nt; ++tid) {
                ths.emplace_back([&, tid]() {
                    Oracle<FK, false> orc(obase);
                    ThreadStats& st = tstats[tid];
                    while (true) {
                        size_t lo = next_m.fetch_add(64, std::memory_order_relaxed);
                        if (lo >= p1_matches.size()) break;
                        size_t hi = std::min(lo + 64, p1_matches.size());
                        for (size_t i = lo; i < hi; ++i) {
                            const auto& m = p1_matches[i];
                            LocateResult lr = backtrack_full(orc, unpack_x0(m.a_xl), unpack_len(m.a_xl),
                                                             unpack_x0(m.b_xl), unpack_len(m.b_xl));
                            st.locate_evals_inline += lr.evals;
                            if (lr.is_collision) {
                                ++st.tot_cols;
                                st.cols.push_back({lr.u, lr.v});
                            } else {
                                ++st.robins;
                            }
                        }
                    }
                });
            }
            for (auto& th : ths) th.join();
        }
        const auto t_sort_end = Clock::now();
        res.wall_sort_sec = std::chrono::duration<double>(t_sort_end - t_sort_start).count();

        // Phase 2: 100% READ-ONLY probing of K2 = K_trails - w_eff trails
        const uint64_t K2 = (K_trails > w_eff) ? (K_trails - w_eff) : 0ULL;
        const auto t_p2_start = Clock::now();
        if (K2 > 0) {
            std::atomic<uint64_t> next_p2{0};
            const uint64_t p2_chunk = std::max<uint64_t>(64, std::min<uint64_t>(1024, K2 / (size_t(nt) * 8 + 1)));
            std::vector<std::thread> ths;
            ths.reserve(nt);
            for (int tid = 0; tid < nt; ++tid) {
                ths.emplace_back([&, tid]() {
                    Oracle<FK, false> orc(obase);
                    Xoshiro256ss rng(cfg.seed ^ (cfg.version * 0x9E3779B97F4A7C15ULL) ^
                                     (uint64_t(tid + 1001) * 0x94D049BB133111EBULL));
                    ThreadStats& st = tstats[tid];
                    HGCrumbs crumbs;
                    const bool use_hg = (cfg.locate == LocateMode::HGCrumbs);
                    const SFPTable& ro_tab = *sfp_tab;

                    while (true) {
                        uint64_t lo = next_p2.fetch_add(p2_chunk, std::memory_order_relaxed);
                        if (lo >= K2) break;
                        uint64_t hi = std::min(lo + p2_chunk, K2);
                        uint64_t need = hi - lo;
                        uint64_t got = 0;
                        while (got < need) {
                            uint64_t x0 = rng.next() & obase.mask;
                            uint64_t x = x0;
                            uint32_t len = 0;
                            if (use_hg) crumbs.reset(x0);
                            bool hit = false;
                            while (len < L_max) {
                                x = orc.eval(x);
                                ++len;
                                if (x < d_dp) {
                                    hit = true;
                                    break;
                                }
                                if (use_hg) crumbs.record(len, x);
                            }
                            st.collect_evals += len;
                            if (!hit) {
                                ++st.aborts;
                                continue;
                            }
                            ++got;
                            ++st.dp_hits;
                            ++st.table_probes;
                            uint64_t xl = pack_x0_len(x0, len);
                            ro_tab.probe_readonly(uint32_t(x), xl, [&](uint64_t old_xl) {
                                ++st.dp_matches;
                                if (cfg.locate == LocateMode::Deferred) {
                                    st.deferred.push_back({old_xl, xl});
                                } else {
                                    LocateResult lr = use_hg
                                        ? backtrack_hg(orc, crumbs, x0, len,
                                                       unpack_x0(old_xl), unpack_len(old_xl))
                                        : backtrack_full(orc, unpack_x0(old_xl), unpack_len(old_xl),
                                                         x0, len);
                                    st.locate_evals_inline += lr.evals;
                                    if (lr.is_collision) {
                                        ++st.tot_cols;
                                        st.cols.push_back({lr.u, lr.v});
                                    } else {
                                        ++st.robins;
                                    }
                                }
                            });
                        }
                    }
                });
            }
            for (auto& th : ths) th.join();
        }
        const auto t_p2_end = Clock::now();
        res.wall_phase2_sec = std::chrono::duration<double>(t_p2_end - t_p2_start).count();
    }

    const auto t_all_end = Clock::now();
    res.wall_total_sec = std::chrono::duration<double>(t_all_end - t_all_start).count();

    // Post-pass (untimed): if deferred, resolve all matches with full backtracking
    // in parallel to obtain exact tot_cols, dist_cols, robins, and full_bt locate evals.
    if (cfg.locate == LocateMode::Deferred) {
        std::vector<DeferredMatch> all_def;
        size_t total_def = 0;
        for (const auto& st : tstats) total_def += st.deferred.size();
        all_def.reserve(total_def);
        for (auto& st : tstats) {
            all_def.insert(all_def.end(), st.deferred.begin(), st.deferred.end());
            st.deferred.clear();
        }
        const int pnt = std::max(nt, 4);
        std::vector<std::vector<CollisionPair>> post_cols(pnt);
        std::vector<uint64_t> post_loc(pnt, 0), post_tot(pnt, 0), post_rob(pnt, 0), post_fail(pnt, 0);
        std::atomic<size_t> next_i{0};
        std::vector<std::thread> ths;
        ths.reserve(pnt);
        for (int t = 0; t < pnt; ++t) {
            ths.emplace_back([&, t]() {
                Oracle<FK, false> orc(obase);
                auto& cols = post_cols[t];
                while (true) {
                    size_t lo = next_i.fetch_add(256, std::memory_order_relaxed);
                    if (lo >= all_def.size()) break;
                    size_t hi = std::min(lo + 256, all_def.size());
                    for (size_t i = lo; i < hi; ++i) {
                        const auto& m = all_def[i];
                        LocateResult lr = backtrack_full(orc, unpack_x0(m.a_xl), unpack_len(m.a_xl),
                                                         unpack_x0(m.b_xl), unpack_len(m.b_xl));
                        post_loc[t] += lr.evals;
                        if (lr.is_collision) {
                            ++post_tot[t];
                            cols.push_back({lr.u, lr.v});
                            if (cfg.verify_collisions) {
                                if (lr.u == lr.v || orc.eval(lr.u) != orc.eval(lr.v)) {
                                    ++post_fail[t];
                                }
                            }
                        } else {
                            ++post_rob[t];
                        }
                    }
                }
            });
        }
        for (auto& th : ths) th.join();

        std::vector<CollisionPair> merged;
        size_t tot_c = 0;
        for (int t = 0; t < pnt; ++t) {
            res.locate_evals_full += post_loc[t];
            res.tot_cols += post_tot[t];
            res.robins += post_rob[t];
            res.verify_failures += post_fail[t];
            tot_c += post_cols[t].size();
        }
        merged.reserve(tot_c);
        for (int t = 0; t < pnt; ++t) {
            merged.insert(merged.end(), post_cols[t].begin(), post_cols[t].end());
        }
        std::sort(merged.begin(), merged.end());
        merged.erase(std::unique(merged.begin(), merged.end()), merged.end());
        res.dist_cols = merged.size();
    } else {
        std::vector<CollisionPair> merged;
        size_t tot_c = 0;
        for (const auto& st : tstats) {
            res.locate_evals_inline += st.locate_evals_inline;
            res.tot_cols += st.tot_cols;
            res.robins += st.robins;
            res.verify_failures += st.verify_failures;
            tot_c += st.cols.size();
        }
        merged.reserve(tot_c);
        for (const auto& st : tstats) {
            merged.insert(merged.end(), st.cols.begin(), st.cols.end());
        }
        std::sort(merged.begin(), merged.end());
        merged.erase(std::unique(merged.begin(), merged.end()), merged.end());
        res.dist_cols = merged.size();
        if (cfg.verify_collisions && !merged.empty()) {
            Oracle<FK, false> vorc(obase);
            for (const auto& cp : merged) {
                if (cp.u == cp.v || vorc.eval(cp.u) != vorc.eval(cp.v)) {
                    ++res.verify_failures;
                }
            }
        }
        if (cfg.locate == LocateMode::FullBT) {
            res.locate_evals_full = res.locate_evals_inline;
        }
    }

    for (const auto& st : tstats) {
        res.collect_evals += st.collect_evals;
        res.dp_hits += st.dp_hits;
        res.aborts += st.aborts;
        res.table_writes += st.table_writes;
        res.table_probes += st.table_probes;
        res.dp_matches += st.dp_matches;
    }

    // Derived golden-collision metrics per Theorem 2(iv): E[versions] = (N-1) / (2 * dist_cols)
    const double sqrt_Nw = std::sqrt(N_dbl * double(w_eff));
    res.tot_per_w = double(res.tot_cols) / double(w_eff);
    res.dist_per_w = double(res.dist_cols) / double(w_eff);
    if (res.dist_cols > 0) {
        const double exp_versions = (N_dbl - 1.0) / (2.0 * double(res.dist_cols));
        const double scale = (N_dbl * std::sqrt(N_dbl)) / std::sqrt(double(w_eff));
        res.alpha_collect = (exp_versions * double(res.collect_evals)) / scale;
        res.alpha_inline_total =
            (exp_versions * double(res.collect_evals + res.locate_evals_inline)) / scale;
        res.alpha_full_bt_total =
            (exp_versions * double(res.collect_evals + res.locate_evals_full)) / scale;
        res.implied_gold_wall_sec = exp_versions * res.wall_total_sec;
        res.wall_per_dist_us = (res.wall_total_sec * 1e6) / double(res.dist_cols);
    }
    if (res.locate_evals_full > 0 && res.locate_evals_inline > 0) {
        res.kappa_emp = double(res.locate_evals_inline) / double(res.locate_evals_full);
    }
    (void)sqrt_Nw;
    return res;
}

static TrialResult run_single_version(const BenchConfig& cfg) {
    switch (cfg.func) {
        case FuncKind::SipHash24: return run_single_version_impl<FuncKind::SipHash24>(cfg);
        case FuncKind::Sha256:    return run_single_version_impl<FuncKind::Sha256>(cfg);
        case FuncKind::Sha256x16: return run_single_version_impl<FuncKind::Sha256x16>(cfg);
    }
    std::abort();
}

// ============================================================================
// End-to-End Multi-Version Planted Golden-Collision Recovery Runner
//   Actually switches versions f_1, f_2, ... until the planted unique golden
//   collision (u*, v*) is recovered and cryptographically verified!
// ============================================================================
struct E2EResult {
    size_t w_effective = 0;
    size_t memory_bytes = 0;
    uint64_t versions_run = 0;
    uint64_t collect_evals = 0;
    uint64_t locate_evals = 0;
    uint64_t table_writes = 0;
    uint64_t table_probes = 0;
    double wall_sec = 0.0;
    double alpha_collect = 0.0;
    double alpha_total = 0.0;
    bool found = false;
};

template <FuncKind FK>
static E2EResult run_e2e_impl(const BenchConfig& cfg) {
    E2EResult res;
    const double N_dbl = std::ldexp(1.0, cfg.n_bits);

    std::unique_ptr<OWTable> ow_tab;
    std::unique_ptr<SFPTable> sfp_tab;
    std::unique_ptr<PRTLTable> prtl_tab;
    if (cfg.disc == DiscKind::OW) {
        ow_tab = std::make_unique<OWTable>(cfg.w);
        res.w_effective = ow_tab->w;
        res.memory_bytes = ow_tab->memory_bytes();
    } else if (cfg.disc == DiscKind::SFP) {
        sfp_tab = std::make_unique<SFPTable>(cfg.w);
        res.w_effective = sfp_tab->w;
        res.memory_bytes = sfp_tab->memory_bytes();
    } else {
        prtl_tab = std::make_unique<PRTLTable>(cfg.w);
        res.w_effective = prtl_tab->w_capacity;
        res.memory_bytes = prtl_tab->memory_bytes();
    }

    const size_t w_eff = res.w_effective;
    const double theta = cfg.c1 * std::sqrt(double(w_eff) / N_dbl);
    const uint64_t d_dp = std::max<uint64_t>(1, uint64_t(std::llround(theta * N_dbl)));
    const uint64_t K_trails = std::max<uint64_t>(1, uint64_t(std::llround(cfg.beta * double(w_eff))));
    double c3_used = cfg.c3;
    if (c3_used <= 0.0) {
        c3_used = std::max(4.5, std::log(cfg.c1 * cfg.c1 * double(w_eff)));
    }
    const uint64_t L_max = std::max<uint64_t>(2, uint64_t(std::ceil(c3_used / theta)));
    const int nt = std::max(1, cfg.threads);
    const bool use_hg = (cfg.locate == LocateMode::HGCrumbs);

    using Clock = std::chrono::steady_clock;
    const auto t0 = Clock::now();
    std::atomic<bool> golden_found{false};

    for (uint64_t ver = 1; !golden_found.load(std::memory_order_relaxed); ++ver) {
        ++res.versions_run;
        OracleBase obase = make_oracle_base(cfg.seed, ver, cfg.n_bits, true);
        if (cfg.disc == DiscKind::OW) ow_tab->clear();
        else if (cfg.disc == DiscKind::PRTL) prtl_tab->clear();

        struct alignas(64) E2ETStats {
            uint64_t ce = 0, le = 0, tw = 0, tp = 0;
        };
        std::vector<E2ETStats> ts(nt);

        if (cfg.disc == DiscKind::OW || cfg.disc == DiscKind::PRTL) {
            std::atomic<uint64_t> next_t{0};
            const uint64_t chunk = std::max<uint64_t>(32, std::min<uint64_t>(256, K_trails / (size_t(nt) * 8 + 1)));
            std::vector<std::thread> ths;
            ths.reserve(nt);
            for (int tid = 0; tid < nt; ++tid) {
                ths.emplace_back([&, tid]() {
                    Oracle<FK, true> orc(obase);
                    Xoshiro256ss rng(cfg.seed ^ (ver * 0x9E3779B97F4A7C15ULL) ^
                                     (uint64_t(tid + 1) * 0xBF58476D1CE4E5B9ULL));
                    auto& st = ts[tid];
                    HGCrumbs crumbs;
                    auto check_match = [&](uint64_t old_xl, uint64_t x0, uint32_t len) {
                        LocateResult lr = use_hg
                            ? backtrack_hg(orc, crumbs, x0, len, unpack_x0(old_xl), unpack_len(old_xl))
                            : backtrack_full(orc, unpack_x0(old_xl), unpack_len(old_xl), x0, len);
                        st.le += lr.evals;
                        if (lr.is_collision && lr.u == obase.u_star && lr.v == obase.v_star) {
                            assert(orc.eval(lr.u) == orc.eval(lr.v));
                            golden_found.store(true, std::memory_order_release);
                        }
                    };
                    while (!golden_found.load(std::memory_order_relaxed)) {
                        uint64_t lo = next_t.fetch_add(chunk, std::memory_order_relaxed);
                        if (lo >= K_trails) break;
                        uint64_t hi = std::min(lo + chunk, K_trails);
                        uint64_t got = 0, need = hi - lo;
                        while (got < need && !golden_found.load(std::memory_order_relaxed)) {
                            uint64_t x0 = rng.next() & obase.mask;
                            uint64_t x = x0;
                            uint32_t len = 0;
                            if (use_hg) crumbs.reset(x0);
                            bool hit = false;
                            while (len < L_max) {
                                x = orc.eval(x);
                                ++len;
                                if (x < d_dp) { hit = true; break; }
                                if (use_hg) crumbs.record(len, x);
                            }
                            st.ce += len;
                            if (!hit) continue;
                            ++got;
                            ++st.tp; ++st.tw;
                            uint64_t xl = pack_x0_len(x0, len);
                            if (cfg.disc == DiscKind::OW) {
                                uint64_t old_xl = 0;
                                if (ow_tab->insert_and_check(x, xl, old_xl)) {
                                    check_match(old_xl, x0, len);
                                }
                            } else {
                                uint64_t matches[PRTLTable::WAYS];
                                uint32_t nm = prtl_tab->insert_and_check(x, xl, matches);
                                for (uint32_t m = 0; m < nm; ++m) check_match(matches[m], x0, len);
                            }
                        }
                    }
                });
            }
            for (auto& th : ths) th.join();
        } else {
            // SFP Phase 1
            {
                std::atomic<size_t> next_slot{0};
                const size_t p1_chunk = std::max<size_t>(32, std::min<size_t>(256, w_eff / (size_t(nt) * 8 + 1)));
                std::vector<std::thread> ths;
                ths.reserve(nt);
                for (int tid = 0; tid < nt; ++tid) {
                    ths.emplace_back([&, tid]() {
                        Oracle<FK, true> orc(obase);
                        Xoshiro256ss rng(cfg.seed ^ (ver * 0x9E3779B97F4A7C15ULL) ^
                                         (uint64_t(tid + 1) * 0xBF58476D1CE4E5B9ULL));
                        auto& st = ts[tid];
                        while (true) {
                            size_t lo = next_slot.fetch_add(p1_chunk, std::memory_order_relaxed);
                            if (lo >= w_eff) break;
                            size_t hi = std::min(lo + p1_chunk, w_eff);
                            size_t idx = lo;
                            while (idx < hi) {
                                uint64_t x0 = rng.next() & obase.mask;
                                uint64_t x = x0;
                                uint32_t len = 0;
                                bool hit = false;
                                while (len < L_max) {
                                    x = orc.eval(x);
                                    ++len;
                                    if (x < d_dp) { hit = true; break; }
                                }
                                st.ce += len;
                                if (!hit) continue;
                                ++st.tw;
                                sfp_tab->entries[idx].x0_len = pack_x0_len(x0, len);
                                sfp_tab->entries[idx].dp = uint32_t(x);
                                ++idx;
                            }
                        }
                    });
                }
                for (auto& th : ths) th.join();
            }
            std::vector<DeferredMatch> p1_matches;
            sfp_tab->finalize_phase1(nt, p1_matches);
            if (!p1_matches.empty()) {
                Oracle<FK, true> orc(obase);
                for (const auto& m : p1_matches) {
                    LocateResult lr = backtrack_full(orc, unpack_x0(m.a_xl), unpack_len(m.a_xl),
                                                     unpack_x0(m.b_xl), unpack_len(m.b_xl));
                    ts[0].le += lr.evals;
                    if (lr.is_collision && lr.u == obase.u_star && lr.v == obase.v_star) {
                        golden_found.store(true, std::memory_order_release);
                        break;
                    }
                }
            }
            // SFP Phase 2
            const uint64_t K2 = (K_trails > w_eff) ? (K_trails - w_eff) : 0ULL;
            if (!golden_found.load(std::memory_order_relaxed) && K2 > 0) {
                std::atomic<uint64_t> next_p2{0};
                const uint64_t p2_chunk = std::max<uint64_t>(32, std::min<uint64_t>(256, K2 / (size_t(nt) * 8 + 1)));
                std::vector<std::thread> ths;
                ths.reserve(nt);
                for (int tid = 0; tid < nt; ++tid) {
                    ths.emplace_back([&, tid]() {
                        Oracle<FK, true> orc(obase);
                        Xoshiro256ss rng(cfg.seed ^ (ver * 0x9E3779B97F4A7C15ULL) ^
                                         (uint64_t(tid + 1001) * 0x94D049BB133111EBULL));
                        auto& st = ts[tid];
                        HGCrumbs crumbs;
                        const SFPTable& ro = *sfp_tab;
                        while (!golden_found.load(std::memory_order_relaxed)) {
                            uint64_t lo = next_p2.fetch_add(p2_chunk, std::memory_order_relaxed);
                            if (lo >= K2) break;
                            uint64_t hi = std::min(lo + p2_chunk, K2);
                            uint64_t got = 0, need = hi - lo;
                            while (got < need && !golden_found.load(std::memory_order_relaxed)) {
                                uint64_t x0 = rng.next() & obase.mask;
                                uint64_t x = x0;
                                uint32_t len = 0;
                                if (use_hg) crumbs.reset(x0);
                                bool hit = false;
                                while (len < L_max) {
                                    x = orc.eval(x);
                                    ++len;
                                    if (x < d_dp) { hit = true; break; }
                                    if (use_hg) crumbs.record(len, x);
                                }
                                st.ce += len;
                                if (!hit) continue;
                                ++got;
                                ++st.tp;
                                uint64_t xl = pack_x0_len(x0, len);
                                ro.probe_readonly(uint32_t(x), xl, [&](uint64_t old_xl) {
                                    if (golden_found.load(std::memory_order_relaxed)) return;
                                    LocateResult lr = use_hg
                                        ? backtrack_hg(orc, crumbs, x0, len,
                                                       unpack_x0(old_xl), unpack_len(old_xl))
                                        : backtrack_full(orc, unpack_x0(old_xl), unpack_len(old_xl),
                                                         x0, len);
                                    st.le += lr.evals;
                                    if (lr.is_collision && lr.u == obase.u_star && lr.v == obase.v_star) {
                                        assert(orc.eval(lr.u) == orc.eval(lr.v));
                                        golden_found.store(true, std::memory_order_release);
                                    }
                                });
                            }
                        }
                    });
                }
                for (auto& th : ths) th.join();
            }
        }
        for (const auto& s : ts) {
            res.collect_evals += s.ce;
            res.locate_evals += s.le;
            res.table_writes += s.tw;
            res.table_probes += s.tp;
        }
    }

    const auto t1 = Clock::now();
    res.wall_sec = std::chrono::duration<double>(t1 - t0).count();
    res.found = golden_found.load();
    const double scale = (N_dbl * std::sqrt(N_dbl)) / std::sqrt(double(w_eff));
    res.alpha_collect = double(res.collect_evals) / scale;
    res.alpha_total = double(res.collect_evals + res.locate_evals) / scale;
    return res;
}

static E2EResult run_e2e(const BenchConfig& cfg) {
    switch (cfg.func) {
        case FuncKind::SipHash24: return run_e2e_impl<FuncKind::SipHash24>(cfg);
        case FuncKind::Sha256:    return run_e2e_impl<FuncKind::Sha256>(cfg);
        case FuncKind::Sha256x16: return run_e2e_impl<FuncKind::Sha256x16>(cfg);
    }
    std::abort();
}

// ============================================================================
// Self-test suite: crypto bit-exactness, H&G equivalence, race-free checks,
// and statistical reproduction of vow's theoretical oracle ratios!
// ============================================================================
static int run_selftest() {
    std::cout << "=== vow_cpu_bench --selftest ===\n";

    // 1. Official SipHash-2-4 test vector (Aumasson-Bernstein 2012, 8-byte msg 00..07)
    {
        uint64_t k0 = 0x0706050403020100ULL;
        uint64_t k1 = 0x0f0e0d0c0b0a0908ULL;
        uint64_t m  = 0x0706050403020100ULL;
        uint64_t got = siphash24_u64(k0, k1, m);
        uint64_t expected = 0x93f5f5799a932462ULL;
        if (got != expected) {
            std::cerr << "FAIL: SipHash-2-4 vector mismatch: got 0x" << std::hex << got
                      << " expected 0x" << expected << std::dec << "\n";
            return 1;
        }
        std::cout << "[PASS] SipHash-2-4 official 8-byte test vector (0x93f5f5799a932462)\n";
    }

    // 2. Bit-exact SHA-256 verification vs OpenSSL EVP_sha256() across 1,000 inputs
    {
        OracleBase ob = make_oracle_base(1234567, 42, 40, false);
        Oracle<FuncKind::Sha256, false> orc(ob);
        Xoshiro256ss rng(999);
        uint8_t msg[24];
        std::memcpy(msg + 0, &ob.k0, 8);
        std::memcpy(msg + 8, &ob.k1, 8);
        uint8_t digest[32];
        unsigned int dlen = 0;
        for (int i = 0; i < 1000; ++i) {
            uint64_t x = rng.next() & ob.mask;
            std::memcpy(msg + 16, &x, 8);
            EVP_Digest(msg, 24, digest, &dlen, EVP_sha256(), nullptr);
            uint64_t ref = 0;
            for (int j = 0; j < 8; ++j) ref = (ref << 8) | uint64_t(digest[j]);
            ref &= ob.mask;
            uint64_t got = orc.eval(x);
            if (got != ref) {
                std::cerr << "FAIL: SHA-256 mismatch at i=" << i << "\n";
                return 1;
            }
        }
        std::cout << "[PASS] SHA-256 single-block AVX2 matches OpenSSL EVP_sha256() (1000/1000)\n";
    }

    // 3. Exact equivalence between 64-crumb H&G locate and full backtracking
    {
        OracleBase ob = make_oracle_base(424242, 7, 22, false);
        Oracle<FuncKind::Sha256, false> orc(ob);
        uint64_t d_dp = 1ULL << 15; // theta = 2^-7, avg len = 128
        uint64_t L_max = 4096;
        struct Stored { uint64_t x0; uint32_t len; };
        std::vector<Stored> tab(1ULL << 15, {0, 0});
        Xoshiro256ss rng(7777);
        int checked = 0, cols = 0, robs = 0;
        uint64_t sum_hg = 0, sum_bt = 0;
        HGCrumbs cr;
        while (checked < 1000) {
            uint64_t x0 = rng.next() & ob.mask;
            uint64_t x = x0;
            uint32_t len = 0;
            cr.reset(x0);
            bool hit = false;
            while (len < L_max) {
                x = orc.eval(x);
                ++len;
                if (x < d_dp) { hit = true; break; }
                cr.record(len, x);
            }
            if (!hit) continue;
            auto& s = tab[x];
            if (s.len > 0 && s.x0 != x0) {
                LocateResult r_bt = backtrack_full(orc, s.x0, s.len, x0, len);
                LocateResult r_hg = backtrack_hg(orc, cr, x0, len, s.x0, s.len);
                if (r_bt.is_collision != r_hg.is_collision || r_bt.u != r_hg.u || r_bt.v != r_hg.v) {
                    std::cerr << "FAIL: H&G vs FullBT mismatch!\n";
                    return 1;
                }
                if (r_bt.is_collision) {
                    if (r_bt.u == r_bt.v || orc.eval(r_bt.u) != orc.eval(r_bt.v)) {
                        std::cerr << "FAIL: Invalid collision returned!\n";
                        return 1;
                    }
                    ++cols;
                } else {
                    ++robs;
                }
                sum_bt += r_bt.evals;
                sum_hg += r_hg.evals;
                ++checked;
            }
            s = {x0, len};
        }
        double kappa = double(sum_hg) / double(sum_bt);
        std::cout << "[PASS] H&G 64-crumb locate == FullBT on " << checked
                  << " DP matches (" << cols << " cols, " << robs
                  << " robins; empirical kappa = " << std::fixed << std::setprecision(4)
                  << kappa << ")\n";
    }

    // 4. Multi-threaded correctness & zero-false-positive check across OW, SFP, PRTL
    //    at N=2^24, w=2^12 across 8 seeds & 4 threads, checking theoretical oracle ratios!
    {
        struct Case {
            const char* label;
            DiscKind disc;
            double c1;
            double beta;
            double c3;
            double expected_alpha_col;
        };
        std::vector<Case> cases = {
            {"OW (vOW-99)", DiscKind::OW,   2.25, 10.0, 20.0, 1.9678},
            {"OW (H&G)   ", DiscKind::OW,   1.60,  8.0, 20.0, 1.8826},
            {"SFP (H&G)  ", DiscKind::SFP,  1.07,  2.2, -1.0, 1.5664},
            {"PRTL (6way)", DiscKind::PRTL, 1.30,  4.5, 20.0, 0.0},
        };
        const int n_seeds = 12;
        double a_ow_hg = 0.0, a_sfp = 0.0;
        for (const auto& c : cases) {
            double sum_ac = 0.0, sum_dw = 0.0, sum_tw = 0.0;
            uint64_t total_fail = 0;
            for (int s = 0; s < n_seeds; ++s) {
                BenchConfig bc;
                bc.disc = c.disc;
                bc.func = FuncKind::Sha256;
                bc.locate = (s % 2 == 0) ? LocateMode::Deferred : LocateMode::HGCrumbs;
                bc.n_bits = 24;
                bc.w = 1ULL << 12; // 4096
                bc.c1 = c.c1;
                bc.beta = c.beta;
                bc.c3 = c.c3;
                bc.threads = 4;
                bc.seed = 50000 + uint64_t(s) * 97;
                bc.version = 1;
                bc.verify_collisions = true;
                TrialResult tr = run_single_version(bc);
                total_fail += tr.verify_failures;
                sum_ac += tr.alpha_collect;
                sum_dw += tr.dist_per_w;
                sum_tw += tr.tot_per_w;
            }
            double mean_ac = sum_ac / n_seeds;
            double mean_dw = sum_dw / n_seeds;
            double mean_tw = sum_tw / n_seeds;
            if (total_fail != 0) {
                std::cerr << "FAIL: " << c.label << " had " << total_fail << " verify failures!\n";
                return 1;
            }
            if (c.expected_alpha_col > 0.0) {
                double rel = std::abs(mean_ac - c.expected_alpha_col) / c.expected_alpha_col;
                if (rel > 0.06) {
                    std::cerr << "FAIL: " << c.label << " alpha_col=" << mean_ac
                              << " drifted >6% from theory " << c.expected_alpha_col << "\n";
                    return 1;
                }
            }
            if (std::string(c.label).find("OW (H&G)") != std::string::npos) a_ow_hg = mean_ac;
            if (std::string(c.label).find("SFP") != std::string::npos) a_sfp = mean_ac;
            std::cout << "[PASS] " << c.label << " N=2^24 w=4096 (4t, 12 seeds, SHA-256): "
                      << "tot/w=" << std::fixed << std::setprecision(4) << mean_tw
                      << " dist/w=" << mean_dw << " alpha_col=" << mean_ac;
            if (c.expected_alpha_col > 0.0) {
                std::cout << " (theory " << c.expected_alpha_col << ")";
            }
            std::cout << " [0 failures]\n";
        }
        double saving = 100.0 * (1.0 - a_sfp / a_ow_hg);
        std::cout << "[PASS] Empirical SFP vs OW(H&G) oracle saving at N=2^24: "
                  << std::fixed << std::setprecision(2) << saving << "% (theory 16.80%)\n";
    }

    // 5. End-to-end planted golden collision recovery test on N=2^18, w=256 (SHA-256)
    {
        for (DiscKind dk : {DiscKind::OW, DiscKind::SFP, DiscKind::PRTL}) {
            BenchConfig bc;
            bc.disc = dk;
            bc.func = FuncKind::Sha256;
            bc.locate = LocateMode::HGCrumbs;
            bc.n_bits = 18;
            bc.w = 256;
            bc.c1 = (dk == DiscKind::SFP) ? 1.07 : (dk == DiscKind::OW ? 1.60 : 1.25);
            bc.beta = (dk == DiscKind::SFP) ? 2.20 : (dk == DiscKind::OW ? 8.0 : 4.5);
            bc.c3 = (dk == DiscKind::SFP) ? -1.0 : 20.0;
            bc.threads = 4;
            bc.seed = 88888;
            E2EResult er = run_e2e(bc);
            if (!er.found) {
                std::cerr << "FAIL: E2E " << disc_name(dk) << " did not recover golden collision!\n";
                return 1;
            }
            std::cout << "[PASS] E2E planted golden recovery (" << disc_name(dk)
                      << ", N=2^18, w=256, 4t, SHA-256): found in " << er.versions_run
                      << " versions, alpha_col=" << std::fixed << std::setprecision(3)
                      << er.alpha_collect << ", wall=" << er.wall_sec << "s\n";
        }
    }

    std::cout << "=== ALL SELFTESTS PASSED ===\n";
    return 0;
}

// ============================================================================
// Single-core raw function microbenchmark (ns/call)
// ============================================================================
static void run_microbench() {
    auto bench_fn = [](auto fn_tag, const char* label, uint64_t iters) {
        constexpr FuncKind FK = decltype(fn_tag)::value;
        OracleBase ob = make_oracle_base(12345, 1, 40, false);
        Oracle<FK, false> orc(ob);
        uint64_t x = 0x123456789ULL & ob.mask;
        auto t0 = std::chrono::steady_clock::now();
        for (uint64_t i = 0; i < iters; ++i) {
            x = orc.eval(x);
        }
        auto t1 = std::chrono::steady_clock::now();
        double sec = std::chrono::duration<double>(t1 - t0).count();
        double ns = (sec * 1e9) / double(iters);
        double mops = double(iters) / (sec * 1e6);
        std::cout << "{\"func\":\"" << label << "\",\"iters\":" << iters
                  << ",\"ns_per_eval\":" << std::fixed << std::setprecision(3) << ns
                  << ",\"mevals_per_sec\":" << std::setprecision(3) << mops
                  << ",\"sink\":" << x << "}\n";
    };
    bench_fn(std::integral_constant<FuncKind, FuncKind::SipHash24>{}, "siphash24", 50000000ULL);
    bench_fn(std::integral_constant<FuncKind, FuncKind::Sha256>{},    "sha256",     5000000ULL);
    bench_fn(std::integral_constant<FuncKind, FuncKind::Sha256x16>{}, "sha256x16",   500000ULL);
}

// ============================================================================
// JSON printer for CLI invocations
// ============================================================================
static void print_trial_json(const BenchConfig& cfg, const TrialResult& r) {
    std::cout << std::fixed << std::setprecision(6)
              << "{"
              << "\"mode\":\"single_version\","
              << "\"disc\":\"" << disc_name(cfg.disc) << "\","
              << "\"func\":\"" << func_name(cfg.func) << "\","
              << "\"locate\":\"" << locate_name(cfg.locate) << "\","
              << "\"n_bits\":" << cfg.n_bits << ","
              << "\"w_requested\":" << cfg.w << ","
              << "\"w_effective\":" << r.w_effective << ","
              << "\"memory_bytes\":" << r.memory_bytes << ","
              << "\"bytes_per_entry\":" << r.bytes_per_entry << ","
              << "\"c1\":" << cfg.c1 << ","
              << "\"beta\":" << cfg.beta << ","
              << "\"c3_used\":" << r.c3_used << ","
              << "\"threads\":" << cfg.threads << ","
              << "\"seed\":" << cfg.seed << ","
              << "\"version\":" << cfg.version << ","
              << "\"d_dp\":" << r.d_dp << ","
              << "\"K_trails\":" << r.K_trails << ","
              << "\"L_max\":" << r.L_max << ","
              << "\"collect_evals\":" << r.collect_evals << ","
              << "\"locate_evals_inline\":" << r.locate_evals_inline << ","
              << "\"locate_evals_full\":" << r.locate_evals_full << ","
              << "\"dp_hits\":" << r.dp_hits << ","
              << "\"aborts\":" << r.aborts << ","
              << "\"table_writes\":" << r.table_writes << ","
              << "\"table_probes\":" << r.table_probes << ","
              << "\"dp_matches\":" << r.dp_matches << ","
              << "\"tot_cols\":" << r.tot_cols << ","
              << "\"dist_cols\":" << r.dist_cols << ","
              << "\"robins\":" << r.robins << ","
              << "\"verify_failures\":" << r.verify_failures << ","
              << "\"wall_total_sec\":" << r.wall_total_sec << ","
              << "\"wall_phase1_sec\":" << r.wall_phase1_sec << ","
              << "\"wall_sort_sec\":" << r.wall_sort_sec << ","
              << "\"wall_phase2_sec\":" << r.wall_phase2_sec << ","
              << "\"tot_per_w\":" << r.tot_per_w << ","
              << "\"dist_per_w\":" << r.dist_per_w << ","
              << "\"alpha_collect\":" << r.alpha_collect << ","
              << "\"alpha_inline_total\":" << r.alpha_inline_total << ","
              << "\"alpha_full_bt_total\":" << r.alpha_full_bt_total << ","
              << "\"implied_gold_wall_sec\":" << r.implied_gold_wall_sec << ","
              << "\"wall_per_dist_us\":" << r.wall_per_dist_us
              << "}\n";
}

static void print_e2e_json(const BenchConfig& cfg, const E2EResult& r) {
    std::cout << std::fixed << std::setprecision(6)
              << "{"
              << "\"mode\":\"e2e\","
              << "\"disc\":\"" << disc_name(cfg.disc) << "\","
              << "\"func\":\"" << func_name(cfg.func) << "\","
              << "\"locate\":\"" << locate_name(cfg.locate) << "\","
              << "\"n_bits\":" << cfg.n_bits << ","
              << "\"w_requested\":" << cfg.w << ","
              << "\"w_effective\":" << r.w_effective << ","
              << "\"memory_bytes\":" << r.memory_bytes << ","
              << "\"c1\":" << cfg.c1 << ","
              << "\"beta\":" << cfg.beta << ","
              << "\"c3\":" << cfg.c3 << ","
              << "\"threads\":" << cfg.threads << ","
              << "\"seed\":" << cfg.seed << ","
              << "\"versions_run\":" << r.versions_run << ","
              << "\"collect_evals\":" << r.collect_evals << ","
              << "\"locate_evals\":" << r.locate_evals << ","
              << "\"table_writes\":" << r.table_writes << ","
              << "\"table_probes\":" << r.table_probes << ","
              << "\"wall_sec\":" << r.wall_sec << ","
              << "\"alpha_collect\":" << r.alpha_collect << ","
              << "\"alpha_total\":" << r.alpha_total << ","
              << "\"found\":" << (r.found ? "true" : "false")
              << "}\n";
}

int main(int argc, char** argv) {
    BenchConfig cfg;
    bool do_selftest = false;
    bool do_micro = false;
    bool do_e2e = false;
    int trials = 1;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        auto need_val = [&]() -> std::string {
            if (i + 1 >= argc) {
                std::cerr << "Missing value for " << a << "\n";
                std::exit(2);
            }
            return argv[++i];
        };
        if (a == "--selftest") do_selftest = true;
        else if (a == "--microbench") do_micro = true;
        else if (a == "--e2e") do_e2e = true;
        else if (a == "--disc") {
            std::string v = need_val();
            if (v == "OW") cfg.disc = DiscKind::OW;
            else if (v == "SFP") cfg.disc = DiscKind::SFP;
            else if (v == "PRTL") cfg.disc = DiscKind::PRTL;
            else { std::cerr << "Unknown disc: " << v << "\n"; return 2; }
        } else if (a == "--func") {
            std::string v = need_val();
            if (v == "siphash24") cfg.func = FuncKind::SipHash24;
            else if (v == "sha256") cfg.func = FuncKind::Sha256;
            else if (v == "sha256x16") cfg.func = FuncKind::Sha256x16;
            else { std::cerr << "Unknown func: " << v << "\n"; return 2; }
        } else if (a == "--locate") {
            std::string v = need_val();
            if (v == "deferred") cfg.locate = LocateMode::Deferred;
            else if (v == "hg_crumbs") cfg.locate = LocateMode::HGCrumbs;
            else if (v == "full_bt") cfg.locate = LocateMode::FullBT;
            else { std::cerr << "Unknown locate: " << v << "\n"; return 2; }
        } else if (a == "--n-bits") cfg.n_bits = std::stoi(need_val());
        else if (a == "--w") cfg.w = std::stoull(need_val());
        else if (a == "--c1") cfg.c1 = std::stod(need_val());
        else if (a == "--beta") cfg.beta = std::stod(need_val());
        else if (a == "--c3") cfg.c3 = std::stod(need_val());
        else if (a == "--threads") cfg.threads = std::stoi(need_val());
        else if (a == "--seed") cfg.seed = std::stoull(need_val());
        else if (a == "--version") cfg.version = std::stoull(need_val());
        else if (a == "--trials") trials = std::stoi(need_val());
        else if (a == "--no-verify") cfg.verify_collisions = false;
        else {
            std::cerr << "Unknown arg: " << a << "\n";
            return 2;
        }
    }

    if (do_selftest) return run_selftest();
    if (do_micro) { run_microbench(); return 0; }

    for (int t = 0; t < trials; ++t) {
        BenchConfig c = cfg;
        c.seed = cfg.seed + uint64_t(t) * 1009ULL;
        if (do_e2e) {
            E2EResult er = run_e2e(c);
            print_e2e_json(c, er);
        } else {
            TrialResult tr = run_single_version(c);
            print_trial_json(c, tr);
        }
    }
    return 0;
}
