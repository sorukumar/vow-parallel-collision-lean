/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import VowParallelCollision.M2.CycleTrappingExact
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Asymptotic Trail Bounds and Parallel DP Collision Union Bound

Proves Theorem 4, conjuncts (1) and (2):
- Sandwich bounds on `unifProb (¬ trailHitsDP d L)` and expectation ceiling
  `unifExpect (trailLen d f L x) ≤ (N / d) * (1 + L / d)`.
- Small-probability parallel DP collision union bound over `m` independent trails of length `≤ t`,
  and elementary reduction via Bernoulli's inequality and the sum-of-squares identity to
  `C(m, 2) * (d / N^2) * t(t + 1)(2t + 1) / 6`.
-/

@[expose] public section

namespace VowParallelCollision

open scoped BigOperators Classical
noncomputable section

/-! ### Structural properties of `trailLen` and `trailHitsDP` -/

lemma trailLen_mem_nonDP {N d : ℕ} {f : Fin N → Fin N} :
    ∀ {L : ℕ} {x : Fin N} {k : ℕ}, 1 ≤ k → k < trailLen d f L x → d ≤ (f^[k] x).val
  | 0, _, _, _, hk => by simp [trailLen] at hk
  | L + 1, x, k, hk1, hk => by
    simp only [trailLen] at hk
    split_ifs at hk with hfx
    · omega
    · cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero => exact Nat.not_lt.mp hfx
        | succ k'' =>
          rw [Function.iterate_succ_apply]
          exact trailLen_mem_nonDP (L := L) (x := f x) (k := k'' + 1) (by omega) (by omega)

lemma lt_trailLen_iff {N d : ℕ} {f : Fin N → Fin N} :
    ∀ {L t : ℕ} {x : Fin N}, 1 ≤ L → t < L →
      (t < trailLen d f L x ↔ ∀ k : ℕ, 1 ≤ k → k ≤ t → d ≤ (f^[k] x).val)
  | 0, _, _, hL, _ => by omega
  | L + 1, 0, x, _, _ => by
    constructor
    · intro _ k hk1 hk0; omega
    · intro _; exact trailLen_pos_of_pos (Nat.succ_pos L) f x
  | L + 1, t + 1, x, _, ht => by
    have hL1 : 1 ≤ L := by omega
    have htL : t < L := by omega
    rw [trailLen]
    by_cases hfx : (f x).val < d
    · simp only [hfx, ↓reduceIte]
      constructor
      · intro h; omega
      · intro hall
        have := hall 1 le_rfl (by omega)
        simp only [Function.iterate_one] at this
        omega
    · simp only [hfx, ↓reduceIte]
      have ih := lt_trailLen_iff (d := d) (f := f) (L := L) (t := t) (x := f x) hL1 htL
      constructor
      · intro h k hk1 hkt
        cases k with
        | zero => omega
        | succ k' =>
          cases k' with
          | zero => exact Nat.not_lt.mp hfx
          | succ k'' =>
            rw [Function.iterate_succ_apply]
            exact ih.mp (by omega) (k'' + 1) (by omega) (by omega)
      · intro hall
        have hsub : ∀ k : ℕ, 1 ≤ k → k ≤ t → d ≤ (f^[k] (f x)).val := by
          intro k hk1 hkt
          rw [← Function.iterate_succ_apply]
          exact hall (k + 1) (by omega) (by omega)
        have := ih.mpr hsub
        omega

lemma not_trailHitsDP_iff {N d : ℕ} {f : Fin N → Fin N} :
    ∀ {L : ℕ} {x : Fin N}, 1 ≤ L →
      (¬ trailHitsDP d L f x ↔ ∀ k : ℕ, 1 ≤ k → k ≤ L → d ≤ (f^[k] x).val)
  | 0, _, hL => by omega
  | 1, x, _ => by
    unfold trailHitsDP
    simp only [trailLen, le_refl, true_and]
    by_cases hfx : (f x).val < d
    · simp only [hfx, ↓reduceIte, Function.iterate_one, not_true_eq_false, false_iff, not_forall]
      exact ⟨1, le_rfl, le_rfl, by simpa using hfx⟩
    · simp only [hfx, ↓reduceIte, Nat.add_zero, Function.iterate_one, not_false_eq_true, true_iff]
      intro k hk1 hk
      have hk_eq : k = 1 := by omega
      subst hk_eq
      simpa using Nat.not_lt.mp hfx
  | L + 2, x, _ => by
    unfold trailHitsDP
    rw [trailLen]
    simp only [show 1 ≤ L + 2 by omega, true_and]
    by_cases hfx : (f x).val < d
    · simp only [hfx, ↓reduceIte, Function.iterate_one, not_true_eq_false, false_iff, not_forall]
      exact ⟨1, le_rfl, by omega, by simpa using hfx⟩
    · simp only [hfx, ↓reduceIte]
      have hiter : f^[1 + trailLen d f (L + 1) (f x)] x = f^[trailLen d f (L + 1) (f x)] (f x) := by
        rw [Nat.add_comm, Function.iterate_succ_apply]
      rw [hiter]
      have ih := not_trailHitsDP_iff (d := d) (f := f) (L := L + 1) (x := f x) (Nat.succ_pos L)
      unfold trailHitsDP at ih
      simp only [show 1 ≤ L + 1 by omega, true_and] at ih
      rw [ih]
      constructor
      · intro hall k hk1 hk
        cases k with
        | zero => omega
        | succ k' =>
          cases k' with
          | zero => simpa using Nat.not_lt.mp hfx
          | succ k'' =>
            rw [Function.iterate_succ_apply]
            exact hall (k'' + 1) (by omega) (by omega)
      · intro hall k hk1 hk
        rw [← Function.iterate_succ_apply]
        exact hall (k + 1) (by omega) (by omega)

lemma trailHitsDP_prefix_inj {N d L : ℕ} {f : Fin N → Fin N} {x : Fin N}
    (hhit : trailHitsDP d L f x) {i j : ℕ}
    (hi : i < trailLen d f L x) (hj : j < trailLen d f L x)
    (heq : f^[i] x = f^[j] x) : i = j := by
  by_contra hne
  have haux : ∀ a b : ℕ, a < b → b < trailLen d f L x → f^[a] x = f^[b] x → False := by
    intro a b hab hbm hfab
    have hnonDP : ∀ r : ℕ, a ≤ r → r < b → d ≤ (f^[r] x).val := by
      intro r har hrb
      by_cases hr0 : r = 0
      · subst hr0
        have ha0 : a = 0 := by omega
        subst ha0
        rw [hfab]
        exact trailLen_mem_nonDP (by omega) hbm
      · exact trailLen_mem_nonDP (by omega) (lt_trans hrb hbm)
    have hstay : ∀ t : ℕ, a ≤ t → ∃ r : ℕ, a ≤ r ∧ r < b ∧ f^[t] x = f^[r] x := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro hat
        by_cases htb : t < b
        · exact ⟨t, hat, htb, rfl⟩
        · have hbt : b ≤ t := Nat.not_lt.mp htb
          have hlt : t - b + a < t := by omega
          obtain ⟨r, har, hrb, hr⟩ := ih (t - b + a) hlt (by omega)
          refine ⟨r, har, hrb, ?_⟩
          have hsplit : t = (t - b) + b := by omega
          conv_lhs => rw [hsplit]
          rw [Function.iterate_add_apply, ← hfab, ← Function.iterate_add_apply]
          exact hr
    obtain ⟨r, har, hrb, hr⟩ := hstay (trailLen d f L x) (by omega)
    have hge : d ≤ (f^[trailLen d f L x] x).val := by
      rw [hr]; exact hnonDP r har hrb
    exact absurd hhit.2 (Nat.not_lt.mpr hge)
  rcases lt_or_gt_of_ne hne with h | h
  · exact haux i j h hj heq
  · exact haux j i h hi heq.symm

lemma not_trailHitsDP_and_not_trapped_inj {N d L : ℕ} {f : Fin N → Fin N} {x : Fin N}
    (hL : 1 ≤ L) (hno : ¬ trailHitsDP d L f x) (hnt : ¬ isTrapped d f x) :
    Function.Injective (fun i : Fin L => f^[i.val] x) := by
  have hall := (not_trailHitsDP_iff hL).mp hno
  intro a b hab
  by_contra hne
  have haux : ∀ i j : ℕ, i < j → j < L → f^[i] x = f^[j] x → False := by
    intro i j hij hjL hfij
    have hnonDP : ∀ r : ℕ, i ≤ r → r < j → d ≤ (f^[r] x).val := by
      intro r hir hrj
      by_cases hr0 : r = 0
      · subst hr0
        have hi0 : i = 0 := by omega
        subst hi0
        rw [hfij]
        exact hall j (by omega) (by omega)
      · exact hall r (by omega) (by omega)
    have hstay : ∀ t : ℕ, i ≤ t → ∃ r : ℕ, i ≤ r ∧ r < j ∧ f^[t] x = f^[r] x := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro hit
        by_cases htj : t < j
        · exact ⟨t, hit, htj, rfl⟩
        · have hjt : j ≤ t := Nat.not_lt.mp htj
          have hlt : t - j + i < t := by omega
          obtain ⟨r, hir, hrj, hr⟩ := ih (t - j + i) hlt (by omega)
          refine ⟨r, hir, hrj, ?_⟩
          have hsplit : t = (t - j) + j := by omega
          conv_lhs => rw [hsplit]
          rw [Function.iterate_add_apply, ← hfij, ← Function.iterate_add_apply]
          exact hr
    apply hnt
    intro t ht1
    by_cases hti : t < i
    · exact hall t ht1 (by omega)
    · obtain ⟨r, hir, hrj, hr⟩ := hstay t (Nat.not_lt.mp hti)
      rw [hr]
      exact hnonDP r hir hrj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · exact haux a.val b.val h b.isLt hab
  · exact haux b.val a.val h a.isLt hab.symm

/-! ### Fiber count for distinct non-DP walks and Theorem 4(1) -/

private lemma card_distinct_nonDP_walk_le {N d L : ℕ} (hd : d ≤ N) (x : Fin N) :
    ((Finset.univ.filter (fun f : Fin N → Fin N =>
      (∀ k : ℕ, 1 ≤ k → k ≤ L → d ≤ (f^[k] x).val) ∧
      Function.Injective (fun i : Fin L => f^[i.val] x))).card : ℝ) ≤
      ((N - d : ℕ) : ℝ) ^ L * (N : ℝ) ^ (N - L) := by
  let GoodF := Finset.univ.filter (fun f : Fin N → Fin N =>
    (∀ k : ℕ, 1 ≤ k → k ≤ L → d ≤ (f^[k] x).val) ∧
    Function.Injective (fun i : Fin L => f^[i.val] x))
  by_cases hLN : L ≤ N
  · let U := {z : Fin N // d ≤ z.val}
    have hUcard : Fintype.card U = N - d := by
      rw [Fintype.card_subtype]
      exact card_nonDP_fin hd
    let fib (y : Fin L → U) : Finset (Fin N → Fin N) :=
      GoodF.filter (fun f => ∀ i : Fin L, f^[i.val + 1] x = (y i).1)
    have hcov : GoodF ⊆ Finset.univ.biUnion fib := by
      intro f hf
      have hf' := (Finset.mem_filter.mp hf).2
      refine Finset.mem_biUnion.mpr ⟨fun i =>
        ⟨f^[i.val + 1] x, hf'.1 (i.val + 1) (by omega) (by omega)⟩,
        Finset.mem_univ _, Finset.mem_filter.mpr ⟨hf, fun _ => rfl⟩⟩
    have hfib_le : ∀ y : Fin L → U, (fib y).card ≤ N ^ (N - L) := by
      intro y
      by_cases hne : (fib y).Nonempty
      · obtain ⟨f₀, hf₀⟩ := hne
        have hf₀G : f₀ ∈ GoodF := (Finset.mem_filter.mp hf₀).1
        have hf₀y : ∀ i : Fin L, f₀^[i.val + 1] x = (y i).1 := (Finset.mem_filter.mp hf₀).2
        have hvinj : Function.Injective (fun i : Fin L => f₀^[i.val] x) :=
          (Finset.mem_filter.mp hf₀G).2.2
        let S : Finset (Fin N) := Finset.univ.image (fun i : Fin L => f₀^[i.val] x)
        have hScard : S.card = L := by
          rw [Finset.card_image_of_injective _ hvinj, Finset.card_univ, Fintype.card_fin]
        have hcompl : (Finset.univ \ S).card = N - L := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hScard]
        -- Any `f ∈ fib y` agrees with `f₀` on `S`.
        have hiter_eq : ∀ f ∈ fib y, ∀ i : Fin L, f^[i.val] x = f₀^[i.val] x := by
          intro f hf i
          have hfy := (Finset.mem_filter.mp hf).2
          cases hi : i.val with
          | zero => simp
          | succ m =>
            have hmL : m < L := by omega
            have h1 := hfy ⟨m, hmL⟩
            have h2 := hf₀y ⟨m, hmL⟩
            exact h1.trans h2.symm
        have hagree : ∀ f ∈ fib y, ∀ z ∈ S, f z = f₀ z := by
          intro f hf z hz
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
          calc f (f₀^[i.val] x) = f (f^[i.val] x) := by rw [hiter_eq f hf i]
            _ = f^[i.val + 1] x := (Function.iterate_succ_apply' f i.val x).symm
            _ = (y i).1 := (Finset.mem_filter.mp hf).2 i
            _ = f₀^[i.val + 1] x := (hf₀y i).symm
            _ = f₀ (f₀^[i.val] x) := Function.iterate_succ_apply' f₀ i.val x
        let res : {f : Fin N → Fin N // f ∈ fib y} → ({z : Fin N // z ∈ Finset.univ \ S} → Fin N) :=
          fun f z => f.1 z.1
        have hres_inj : Function.Injective res := by
          intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq
          apply Subtype.ext
          funext z
          by_cases hz : z ∈ S
          · exact (hagree f₁ hf₁ z hz).trans (hagree f₂ hf₂ z hz).symm
          · exact congrFun heq ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩⟩
        have hle := Fintype.card_le_of_injective res hres_inj
        rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hcompl] at hle
        exact hle
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    have hnat : GoodF.card ≤ (N - d) ^ L * N ^ (N - L) := by
      calc GoodF.card ≤ (Finset.univ.biUnion fib).card := Finset.card_le_card hcov
        _ ≤ ∑ y : Fin L → U, (fib y).card := Finset.card_biUnion_le
        _ ≤ ∑ _y : Fin L → U, N ^ (N - L) := Finset.sum_le_sum (fun y _ => hfib_le y)
        _ = Fintype.card (Fin L → U) * N ^ (N - L) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ = (N - d) ^ L * N ^ (N - L) := by
            rw [Fintype.card_fun, Fintype.card_fin, hUcard]
    exact_mod_cast hnat
  · have hempty : GoodF = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro f hf
      have hinj := (Finset.mem_filter.mp hf).2.2
      have hle := Fintype.card_le_of_injective _ hinj
      rw [Fintype.card_fin, Fintype.card_fin] at hle
      omega
    change (GoodF.card : ℝ) ≤ _
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity

private lemma unifProb_not_trailHitsDP_and_not_trapped_le {N d L : ℕ}
    (hN : 1 ≤ N) (hd : d ≤ N) (hL : 1 ≤ L) :
    unifProb (fun p : (Fin N → Fin N) × Fin N => ¬ trailHitsDP d L p.1 p.2 ∧ ¬ isTrapped d p.1 p.2) ≤
      (1 - (d : ℝ) / (N : ℝ)) ^ L := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let Q : (Fin N → Fin N) × Fin N → Prop := fun p =>
    (∀ k : ℕ, 1 ≤ k → k ≤ L → d ≤ (p.1^[k] p.2).val) ∧
    Function.Injective (fun i : Fin L => p.1^[i.val] p.2)
  have hmono : unifProb (fun p : (Fin N → Fin N) × Fin N => ¬ trailHitsDP d L p.1 p.2 ∧ ¬ isTrapped d p.1 p.2) ≤
      unifProb Q := by
    refine unifProb_mono (fun p ⟨hno, hnt⟩ => ?_)
    exact ⟨(not_trailHitsDP_iff hL).mp hno, not_trailHitsDP_and_not_trapped_inj hL hno hnt⟩
  refine le_trans hmono ?_
  by_cases hLN : L ≤ N
  · unfold unifProb
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
    have hcard :
        (@Finset.filter _ Q (Classical.decPred Q) Finset.univ).card =
          ∑ x : Fin N, (Finset.univ.filter (fun f : Fin N → Fin N =>
            (∀ k : ℕ, 1 ≤ k → k ≤ L → d ≤ (f^[k] x).val) ∧
            Function.Injective (fun i : Fin L => f^[i.val] x))).card := by
      rw [Finset.card_filter]
      have h1 : (Finset.univ : Finset ((Fin N → Fin N) × Fin N)) =
          Finset.univ ×ˢ Finset.univ := (Finset.univ_product_univ).symm
      rw [h1, Finset.sum_product_right]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl (fun f _ => by split_ifs <;> rfl)
    have hcard_eq : (Finset.univ.filter Q).card = (@Finset.filter _ Q (Classical.decPred Q) Finset.univ).card := by
      congr 1; exact (Finset.filter_congr_decidable _ _ _).symm
    convert (show ((@Finset.filter _ Q (Classical.decPred Q) Finset.univ).card : ℝ) / ((N : ℝ) ^ N * (N : ℝ)) ≤
        (1 - (d : ℝ) / (N : ℝ)) ^ L from ?_) using 2
    rw [hcard, Nat.cast_sum, Finset.sum_div]
    have hterm : ∀ x : Fin N,
        ((Finset.univ.filter (fun f : Fin N → Fin N =>
          (∀ k : ℕ, 1 ≤ k → k ≤ L → d ≤ (f^[k] x).val) ∧
          Function.Injective (fun i : Fin L => f^[i.val] x))).card : ℝ) / ((N : ℝ) ^ N * (N : ℝ)) ≤
          (1 - (d : ℝ) / (N : ℝ)) ^ L / (N : ℝ) := by
      intro x
      have hle := card_distinct_nonDP_walk_le (N := N) (d := d) (L := L) hd x
      have hdiv := div_le_div_of_nonneg_right hle (show (0 : ℝ) ≤ (N : ℝ) ^ N * (N : ℝ) by positivity)
      refine le_trans hdiv ?_
      have hsub : 1 - (d : ℝ) / (N : ℝ) = ((N - d : ℕ) : ℝ) / (N : ℝ) := by
        rw [Nat.cast_sub hd]; field_simp [hNpos.ne']
      rw [hsub, div_pow]
      have hpow : (N : ℝ) ^ N = (N : ℝ) ^ L * (N : ℝ) ^ (N - L) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      field_simp [hNpos.ne']
      exact le_rfl
    calc ∑ x : Fin N,
            ((Finset.univ.filter (fun f : Fin N → Fin N =>
              (∀ k : ℕ, 1 ≤ k → k ≤ L → d ≤ (f^[k] x).val) ∧
              Function.Injective (fun i : Fin L => f^[i.val] x))).card : ℝ) / ((N : ℝ) ^ N * (N : ℝ))
        ≤ ∑ _x : Fin N, (1 - (d : ℝ) / (N : ℝ)) ^ L / (N : ℝ) :=
          Finset.sum_le_sum (fun x _ => hterm x)
      _ = (N : ℝ) * ((1 - (d : ℝ) / (N : ℝ)) ^ L / (N : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (1 - (d : ℝ) / (N : ℝ)) ^ L := by field_simp [hNpos.ne']
  · unfold unifProb
    have hzero : (Finset.univ.filter Q).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hle := Fintype.card_le_of_injective _ (Finset.mem_filter.mp hp).2.2
      rw [Fintype.card_fin, Fintype.card_fin] at hle
      omega
    have hrhs : ((0 : ℕ) : ℝ) / (Fintype.card ((Fin N → Fin N) × Fin N) : ℝ) ≤
        (1 - (d : ℝ) / (N : ℝ)) ^ L := by
      rw [Nat.cast_zero, zero_div]
      have hdN : (d : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hd)
      exact pow_nonneg (by linarith) L
    convert hrhs using 3
    exact (congrArg Finset.card (Finset.filter_congr_decidable _ _ _)).trans hzero

/-- **Theorem 4 (conjunct 1).** Non-asymptotic trail failure sandwich and expected trail length bound. -/
theorem trail_failure_sandwich_and_expect_le (N d L : ℕ) (hd1 : 1 ≤ d) (hdN : d ≤ N) (hL : 1 ≤ L) :
    pTrapFormula N d ≤ unifProb (fun p : (Fin N → Fin N) × Fin N => ¬ trailHitsDP d L p.1 p.2) ∧
    unifProb (fun p : (Fin N → Fin N) × Fin N => ¬ trailHitsDP d L p.1 p.2) ≤
      pTrapFormula N d + (1 - (d : ℝ) / (N : ℝ)) ^ L ∧
    unifExpect (fun p : (Fin N → Fin N) × Fin N => (trailLen d p.1 L p.2 : ℝ)) ≤
      ((N : ℝ) / (d : ℝ)) * (1 + (L : ℝ) / (d : ℝ)) := by
  have hN : 1 ≤ N := le_trans hd1 hdN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlo : ∀ L' : ℕ, 1 ≤ L' →
      pTrapFormula N d ≤ unifProb (fun p : (Fin N → Fin N) × Fin N => ¬ trailHitsDP d L' p.1 p.2) := by
    intro L' hL'
    rw [← unifProb_isTrapped_eq_pTrapFormula N d hN hdN]
    refine unifProb_mono (fun p htrap => ?_)
    exact (not_trailHitsDP_iff hL').mpr (fun k hk1 _ => htrap k hk1)
  have hhi : ∀ L' : ℕ, 1 ≤ L' →
      unifProb (fun p : (Fin N → Fin N) × Fin N => ¬ trailHitsDP d L' p.1 p.2) ≤
        pTrapFormula N d + (1 - (d : ℝ) / (N : ℝ)) ^ L' := by
    intro L' hL'
    have hsub : unifProb (fun p : (Fin N → Fin N) × Fin N => ¬ trailHitsDP d L' p.1 p.2) ≤
        unifProb (fun p : (Fin N → Fin N) × Fin N =>
          isTrapped d p.1 p.2 ∨ (¬ trailHitsDP d L' p.1 p.2 ∧ ¬ isTrapped d p.1 p.2)) := by
      refine unifProb_mono (fun p hno => ?_)
      by_cases ht : isTrapped d p.1 p.2
      · exact Or.inl ht
      · exact Or.inr ⟨hno, ht⟩
    calc unifProb (fun p : (Fin N → Fin N) × Fin N => ¬ trailHitsDP d L' p.1 p.2)
        ≤ unifProb (fun p : (Fin N → Fin N) × Fin N => isTrapped d p.1 p.2) +
            unifProb (fun p : (Fin N → Fin N) × Fin N => ¬ trailHitsDP d L' p.1 p.2 ∧ ¬ isTrapped d p.1 p.2) :=
          le_trans hsub (unifProb_union_le _ _)
      _ ≤ pTrapFormula N d + (1 - (d : ℝ) / (N : ℝ)) ^ L' := by
          rw [unifProb_isTrapped_eq_pTrapFormula N d hN hdN]
          linarith [unifProb_not_trailHitsDP_and_not_trapped_le hN hdN hL']
  refine ⟨hlo L hL, hhi L hL, ?_⟩
  -- Layer-cake decomposition for expected trail length: `n = ∑_{t < L} 1_{t < n}` for `n ≤ L`.
  have hlayer : ∀ p : (Fin N → Fin N) × Fin N,
      (trailLen d p.1 L p.2 : ℝ) = ∑ t ∈ Finset.range L, if t < trailLen d p.1 L p.2 then (1 : ℝ) else 0 := by
    intro p
    have hle : trailLen d p.1 L p.2 ≤ L := trailLen_le p.1 p.2
    rw [Finset.sum_boole]
    have hfilt : (Finset.range L).filter (fun t => t < trailLen d p.1 L p.2) =
        Finset.range (trailLen d p.1 L p.2) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt, Finset.card_range]
  have hexp_eq :
      unifExpect (fun p : (Fin N → Fin N) × Fin N => (trailLen d p.1 L p.2 : ℝ)) =
        ∑ t ∈ Finset.range L, unifProb (fun p : (Fin N → Fin N) × Fin N => t < trailLen d p.1 L p.2) := by
    have h1 : (fun p : (Fin N → Fin N) × Fin N => (trailLen d p.1 L p.2 : ℝ)) =
        fun p => ∑ t ∈ Finset.range L, if t < trailLen d p.1 L p.2 then (1 : ℝ) else 0 :=
      funext hlayer
    rw [h1, unifExpect_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [unifProb_eq_unifExpect_ite]
    unfold unifExpect
    congr 1
    refine Finset.sum_congr rfl (fun p _ => by dsimp only; split_ifs <;> rfl)
  rw [hexp_eq]
  have hterm : ∀ t ∈ Finset.range L,
      unifProb (fun p : (Fin N → Fin N) × Fin N => t < trailLen d p.1 L p.2) ≤
        pTrapFormula N d + (1 - (d : ℝ) / (N : ℝ)) ^ t := by
    intro t ht
    have htL : t < L := Finset.mem_range.mp ht
    cases t with
    | zero =>
      simp only [pow_zero]
      have h1 : unifProb (fun p : (Fin N → Fin N) × Fin N => 0 < trailLen d p.1 L p.2) ≤ 1 :=
        unifProb_le_one _
      have htrap0 : 0 ≤ pTrapFormula N d := by
        rw [← unifProb_isTrapped_eq_pTrapFormula N d hN hdN]
        exact unifProb_nonneg _
      linarith
    | succ t' =>
      have hiff : ∀ p : (Fin N → Fin N) × Fin N,
          t' + 1 < trailLen d p.1 L p.2 ↔ ¬ trailHitsDP d (t' + 1) p.1 p.2 := fun p =>
        (lt_trailLen_iff hL htL).trans (not_trailHitsDP_iff (Nat.succ_pos t')).symm
      have heq_p : unifProb (fun p : (Fin N → Fin N) × Fin N => t' + 1 < trailLen d p.1 L p.2) =
          unifProb (fun p : (Fin N → Fin N) × Fin N => ¬ trailHitsDP d (t' + 1) p.1 p.2) := by
        unfold unifProb
        congr 1
        congr 1
        congr 1
        ext p
        simp [hiff p]
      rw [heq_p]
      exact hhi (t' + 1) (Nat.succ_pos t')
  have hsum_le :
      ∑ t ∈ Finset.range L, unifProb (fun p : (Fin N → Fin N) × Fin N => t < trailLen d p.1 L p.2) ≤
        (L : ℝ) * pTrapFormula N d + ∑ t ∈ Finset.range L, (1 - (d : ℝ) / (N : ℝ)) ^ t := by
    calc ∑ t ∈ Finset.range L, unifProb (fun p : (Fin N → Fin N) × Fin N => t < trailLen d p.1 L p.2)
        ≤ ∑ t ∈ Finset.range L, (pTrapFormula N d + (1 - (d : ℝ) / (N : ℝ)) ^ t) :=
          Finset.sum_le_sum hterm
      _ = (L : ℝ) * pTrapFormula N d + ∑ t ∈ Finset.range L, (1 - (d : ℝ) / (N : ℝ)) ^ t := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hgeom : ∑ t ∈ Finset.range L, (1 - (d : ℝ) / (N : ℝ)) ^ t ≤ (N : ℝ) / (d : ℝ) := by
    have hθ : (0 : ℝ) < (d : ℝ) / (N : ℝ) := by positivity
    have h1 : (1 - (d : ℝ) / (N : ℝ)) ≠ 1 := by linarith
    rw [geom_sum_eq h1]
    have hpow0 : 0 ≤ (1 - (d : ℝ) / (N : ℝ)) ^ L := by
      have : (d : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hdN)
      exact pow_nonneg (by linarith) L
    have hrew : ((1 - (d : ℝ) / (N : ℝ)) ^ L - 1) / (1 - (d : ℝ) / (N : ℝ) - 1) =
        (1 - (1 - (d : ℝ) / (N : ℝ)) ^ L) / ((d : ℝ) / (N : ℝ)) := by
      have hdN0 : (1 - (d : ℝ) / (N : ℝ) - 1) = -((d : ℝ) / (N : ℝ)) := by ring
      rw [hdN0, div_neg, ← neg_div, neg_sub]
    rw [hrew, div_le_iff₀ hθ]
    have hmul : ((N : ℝ) / (d : ℝ)) * ((d : ℝ) / (N : ℝ)) = 1 := by
      field_simp [hNpos.ne', hdpos.ne']
    linarith
  have htrap_le : (L : ℝ) * pTrapFormula N d ≤ (L : ℝ) * ((N : ℝ) / (d : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left (pTrapFormula_le_div_sq N d hd1 hdN) (Nat.cast_nonneg L)
  have hrhs : (L : ℝ) * ((N : ℝ) / (d : ℝ) ^ 2) + (N : ℝ) / (d : ℝ) =
      ((N : ℝ) / (d : ℝ)) * (1 + (L : ℝ) / (d : ℝ)) := by
    field_simp [hdpos.ne']; ring
  linarith

/-! ### Disjoint-prefix decomposition and parallel DP collision union bound (Theorem 4(2)) -/

/-- Concatenated visited-vertex sequence `(a_0, ..., a_{s₁}, b_0, ..., b_{s₂}, c_0, ..., c_{s-1})`
for two trails merging after `s₁` and `s₂` steps and running `s` non-DP suffix steps. -/
private def collideSeq {N : ℕ} (s₁ s₂ s : ℕ) (f : Fin N → Fin N) (x₁ x₂ : Fin N) :
    Fin (s₁ + s₂ + 2 + s) → Fin N := fun idx =>
  if _h1 : idx.val < s₁ + 1 then
    f^[idx.val] x₁
  else if _h2 : idx.val < s₁ + 1 + (s₂ + 1) then
    f^[idx.val - (s₁ + 1)] x₂
  else
    f^[idx.val - (s₁ + s₂ + 2)] (f^[s₁ + 1] x₁)

/-- Event that trails from `x₁, x₂` merge at step `(s₁, s₂)` and hit `D` after `s` suffix steps. -/
private def collideAtSteps {N : ℕ} (d s₁ s₂ s : ℕ) (p : (Fin N → Fin N) × Fin N × Fin N) : Prop :=
  let f := p.1; let x₁ := p.2.1; let x₂ := p.2.2
  let y := f^[s₁ + 1] x₁
  Function.Injective (collideSeq s₁ s₂ s f x₁ x₂) ∧
    f^[s₂ + 1] x₂ = y ∧
    (∀ k < s, d ≤ (f^[k] y).val) ∧
    (f^[s] y).val < d

private lemma trailsCollideAt_implies_collideAtSteps {N d t : ℕ} {f : Fin N → Fin N}
    {x₁ x₂ u v : Fin N} (hcol : trailsCollideAt d t f x₁ x₂ u v) :
    ∃ s₁ ∈ Finset.range t, ∃ s₂ ∈ Finset.range t, ∃ s ∈ Finset.range (t - max s₁ s₂),
      collideAtSteps d s₁ s₂ s (f, x₁, x₂) := by
  obtain ⟨hhit1, hhit2, _, huv, hfuv, ⟨s₁, hs₁L, hsu⟩, ⟨s₂, hs₂L, hsv⟩⟩ := hcol
  set L₁ := trailLen d f t x₁
  set L₂ := trailLen d f t x₂
  have hL₁_le : L₁ ≤ t := trailLen_le f x₁
  have hL₂_le : L₂ ≤ t := trailLen_le f x₂
  set y := f^[s₁ + 1] x₁
  have hy2 : f^[s₂ + 1] x₂ = y := by
    simp only [y, Function.iterate_succ_apply', hsu, hsv, hfuv]
  -- Both trails share the exact same suffix length `s = L₁ - (s₁ + 1) = L₂ - (s₂ + 1)`.
  set s := L₁ - (s₁ + 1)
  have hs_dp : (f^[s] y).val < d := by
    have : f^[s] y = f^[L₁] x₁ := by
      simp only [y, ← Function.iterate_add_apply]
      congr 1; omega
    rw [this]; exact hhit1.2
  have hs_nonDP : ∀ k < s, d ≤ (f^[k] y).val := by
    intro k hk
    have : f^[k] y = f^[k + (s₁ + 1)] x₁ := by
      simp only [y, ← Function.iterate_add_apply]
    rw [this]
    exact trailLen_mem_nonDP (L := t) (by omega) (by omega)
  have hL₂_eq : L₂ = s₂ + 1 + s := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk : L₂ - (s₂ + 1) < s := by omega
      have hge := hs_nonDP (L₂ - (s₂ + 1)) hk
      have heq : f^[L₂ - (s₂ + 1)] y = f^[L₂] x₂ := by
        rw [← hy2, ← Function.iterate_add_apply]
        congr 1; omega
      rw [heq] at hge
      exact absurd hhit2.2 (Nat.not_lt.mpr hge)
    · have hge : d ≤ (f^[s + (s₂ + 1)] x₂).val := trailLen_mem_nonDP (L := t) (by omega) (by omega)
      have heq : f^[s + (s₂ + 1)] x₂ = f^[s] y := by
        rw [← hy2, ← Function.iterate_add_apply]
      rw [heq] at hge
      exact absurd hs_dp (Nat.not_lt.mpr hge)
  have hs_lt : s < t - max s₁ s₂ := by omega
  refine ⟨s₁, Finset.mem_range.mpr (by omega), s₂, Finset.mem_range.mpr (by omega),
    s, Finset.mem_range.mpr hs_lt, ?_, hy2, hs_nonDP, hs_dp⟩
  -- Prove injectivity of `collideSeq s₁ s₂ s f x₁ x₂`.
  have hdisj : ∀ i ≤ s₁, ∀ j ≤ s₂, f^[i] x₁ ≠ f^[j] x₂ := by
    intro i hi j hj heq
    by_cases hdiff : s₁ - i = s₂ - j
    · have hu_eq : u = v := by
        rw [← hsu, ← hsv]
        have h1 : s₁ = (s₁ - i) + i := by omega
        have h2 : s₂ = (s₂ - j) + j := by omega
        conv_lhs => rw [h1]
        conv_rhs => rw [h2]
        rw [Function.iterate_add_apply, Function.iterate_add_apply, heq, hdiff]
      exact huv hu_eq
    · rcases lt_or_gt_of_ne hdiff with hlt | hgt
      · -- `m = j + (s₁ - i) + 1` satisfies `1 ≤ m ≤ s₂ < L₂`, yet `f^[m] x₂ = f^[s₂ + 1] x₂`.
        set m := j + (s₁ - i) + 1
        have hm1 : 1 ≤ m := by omega
        have hms₂ : m ≤ s₂ := by omega
        have hm_eq : f^[m] x₂ = f^[s₂ + 1] x₂ := by
          have hsplit : m = (s₁ - i + 1) + j := by omega
          rw [hsplit, Function.iterate_add_apply, ← heq, ← Function.iterate_add_apply]
          have hs1eq : s₁ - i + 1 + i = s₁ + 1 := by omega
          rw [hs1eq, hy2]
        by_cases htop : s₂ + 1 = L₂
        · have hge : d ≤ (f^[m] x₂).val := trailLen_mem_nonDP (L := t) hm1 (by omega)
          rw [hm_eq, htop] at hge
          exact absurd hhit2.2 (Nat.not_lt.mpr hge)
        · have := trailHitsDP_prefix_inj hhit2 (by omega : m < L₂) (by omega : s₂ + 1 < L₂) hm_eq
          omega
      · set m := i + (s₂ - j) + 1
        have hm1 : 1 ≤ m := by omega
        have hms₁ : m ≤ s₁ := by omega
        have hm_eq : f^[m] x₁ = f^[s₁ + 1] x₁ := by
          have hsplit : m = (s₂ - j + 1) + i := by omega
          rw [hsplit, Function.iterate_add_apply, heq, ← Function.iterate_add_apply]
          have hs2eq : s₂ - j + 1 + j = s₂ + 1 := by omega
          rw [hs2eq, hy2]
        by_cases htop : s₁ + 1 = L₁
        · have hge : d ≤ (f^[m] x₁).val := trailLen_mem_nonDP (L := t) hm1 (by omega)
          rw [hm_eq, htop] at hge
          exact absurd hhit1.2 (Nat.not_lt.mpr hge)
        · have := trailHitsDP_prefix_inj hhit1 (by omega : m < L₁) (by omega : s₁ + 1 < L₁) hm_eq
          omega
  have hy2' : f^[s₁ + 1] x₁ = f^[s₂ + 1] x₂ := hy2.symm
  intro idx₁ idx₂ heq
  dsimp only [collideSeq] at heq
  by_cases ha1 : idx₁.val < s₁ + 1
  · simp only [ha1, ↓reduceDIte] at heq
    by_cases hb1 : idx₂.val < s₁ + 1
    · simp only [hb1, ↓reduceDIte] at heq
      exact Fin.ext (trailHitsDP_prefix_inj hhit1 (by omega) (by omega) heq)
    · by_cases hb2 : idx₂.val < s₁ + 1 + (s₂ + 1)
      · simp only [hb1, hb2, ↓reduceDIte] at heq
        exact absurd heq (hdisj idx₁.val (by omega) (idx₂.val - (s₁ + 1)) (by omega))
      · simp only [hb1, hb2, ↓reduceDIte] at heq
        rw [← Function.iterate_add_apply] at heq
        have := trailHitsDP_prefix_inj hhit1 (by omega) (by omega : idx₂.val - (s₁ + s₂ + 2) + (s₁ + 1) < L₁) heq
        omega
  · by_cases ha2 : idx₁.val < s₁ + 1 + (s₂ + 1)
    · simp only [ha1, ha2, ↓reduceDIte] at heq
      by_cases hb1 : idx₂.val < s₁ + 1
      · simp only [hb1, ↓reduceDIte] at heq
        exact absurd heq.symm (hdisj idx₂.val (by omega) (idx₁.val - (s₁ + 1)) (by omega))
      · by_cases hb2 : idx₂.val < s₁ + 1 + (s₂ + 1)
        · simp only [hb1, hb2, ↓reduceDIte] at heq
          have := trailHitsDP_prefix_inj hhit2 (by omega) (by omega) heq
          exact Fin.ext (by omega)
        · simp only [hb1, hb2, ↓reduceDIte] at heq
          rw [hy2', ← Function.iterate_add_apply] at heq
          have := trailHitsDP_prefix_inj hhit2 (by omega) (by omega : idx₂.val - (s₁ + s₂ + 2) + (s₂ + 1) < L₂) heq
          omega
    · simp only [ha1, ha2, ↓reduceDIte] at heq
      by_cases hb1 : idx₂.val < s₁ + 1
      · simp only [hb1, ↓reduceDIte] at heq
        rw [← Function.iterate_add_apply] at heq
        have := trailHitsDP_prefix_inj hhit1 (by omega : idx₁.val - (s₁ + s₂ + 2) + (s₁ + 1) < L₁) (by omega) heq
        omega
      · by_cases hb2 : idx₂.val < s₁ + 1 + (s₂ + 1)
        · simp only [hb1, hb2, ↓reduceDIte] at heq
          rw [hy2', ← Function.iterate_add_apply] at heq
          have := trailHitsDP_prefix_inj hhit2 (by omega : idx₁.val - (s₁ + s₂ + 2) + (s₂ + 1) < L₂) (by omega) heq
          omega
        · simp only [hb1, hb2, ↓reduceDIte] at heq
          rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at heq
          have := trailHitsDP_prefix_inj hhit1 (by omega : idx₁.val - (s₁ + s₂ + 2) + (s₁ + 1) < L₁)
            (by omega : idx₂.val - (s₁ + s₂ + 2) + (s₁ + 1) < L₁) heq
          exact Fin.ext (by omega)

private lemma unifProb_collideAtSteps_le {N d s₁ s₂ s : ℕ} (hN : 1 ≤ N) (hd : d ≤ N) :
    unifProb (collideAtSteps (N := N) d s₁ s₂ s) ≤
      (1 / (N : ℝ)) * (1 - (d : ℝ) / (N : ℝ)) ^ s * ((d : ℝ) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let K := s₁ + s₂ + 2 + s
  let GoodP := Finset.univ.filter (collideAtSteps (N := N) d s₁ s₂ s)
  by_cases hKN : K ≤ N
  · let U := {z : Fin N // d ≤ z.val}
    let D := {z : Fin N // z.val < d}
    have hUcard : Fintype.card U = N - d := by rw [Fintype.card_subtype]; exact card_nonDP_fin hd
    have hDcard : Fintype.card D = d := by rw [Fintype.card_subtype]; exact card_dp_fin hd
    let Tup := (Fin (s₁ + 1) → Fin N) × (Fin (s₂ + 1) → Fin N) × (Fin s → U) × D
    let fib (τ : Tup) : Finset ((Fin N → Fin N) × Fin N × Fin N) :=
      GoodP.filter (fun p =>
        (∀ i : Fin (s₁ + 1), p.1^[i.val] p.2.1 = τ.1 i) ∧
        (∀ j : Fin (s₂ + 1), p.1^[j.val] p.2.2 = τ.2.1 j) ∧
        (∀ k : Fin s, p.1^[k.val] (p.1^[s₁ + 1] p.2.1) = (τ.2.2.1 k).1) ∧
        p.1^[s] (p.1^[s₁ + 1] p.2.1) = τ.2.2.2.1)
    have hcov : GoodP ⊆ Finset.univ.biUnion fib := by
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      let τ : Tup :=
        (fun i => p.1^[i.val] p.2.1,
         fun j => p.1^[j.val] p.2.2,
         fun k => ⟨p.1^[k.val] (p.1^[s₁ + 1] p.2.1), hp'.2.2.1 k.val k.isLt⟩,
         ⟨p.1^[s] (p.1^[s₁ + 1] p.2.1), hp'.2.2.2⟩)
      exact Finset.mem_biUnion.mpr ⟨τ, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hp, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩⟩
    have hfib_le : ∀ τ : Tup, (fib τ).card ≤ N ^ (N - K) := by
      intro τ
      by_cases hne : (fib τ).Nonempty
      · obtain ⟨p₀, hp₀⟩ := hne
        have hp₀G : p₀ ∈ GoodP := (Finset.mem_filter.mp hp₀).1
        have hp₀τ := (Finset.mem_filter.mp hp₀).2
        have hvinj : Function.Injective (collideSeq s₁ s₂ s p₀.1 p₀.2.1 p₀.2.2) :=
          (Finset.mem_filter.mp hp₀G).2.1
        let S : Finset (Fin N) := Finset.univ.image (collideSeq s₁ s₂ s p₀.1 p₀.2.1 p₀.2.2)
        have hScard : S.card = K := by
          rw [Finset.card_image_of_injective _ hvinj, Finset.card_univ, Fintype.card_fin]
        have hcompl : (Finset.univ \ S).card = N - K := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hScard]
        -- Every `p ∈ fib τ` has the same `x₁, x₂` and the same values of `p.1` on `S`.
        have hagree : ∀ p ∈ fib τ, p.2.1 = p₀.2.1 ∧ p.2.2 = p₀.2.2 ∧ ∀ z ∈ S, p.1 z = p₀.1 z := by
          intro p hp
          have hpG : p ∈ GoodP := (Finset.mem_filter.mp hp).1
          have hp' := (Finset.mem_filter.mp hpG).2
          have hpτ := (Finset.mem_filter.mp hp).2
          have hx1 : p.2.1 = p₀.2.1 := by
            have h1 := hpτ.1 ⟨0, Nat.zero_lt_succ s₁⟩
            have h2 := hp₀τ.1 ⟨0, Nat.zero_lt_succ s₁⟩
            simpa using h1.trans h2.symm
          have hx2 : p.2.2 = p₀.2.2 := by
            have h1 := hpτ.2.1 ⟨0, Nat.zero_lt_succ s₂⟩
            have h2 := hp₀τ.2.1 ⟨0, Nat.zero_lt_succ s₂⟩
            simpa using h1.trans h2.symm
          have hy_eq : p.1^[s₁ + 1] p.2.1 = p₀.1^[s₁ + 1] p₀.2.1 := by
            cases s with
            | zero =>
              have h1 := hpτ.2.2.2
              have h2 := hp₀τ.2.2.2
              simpa using h1.trans h2.symm
            | succ s' =>
              have h1 := hpτ.2.2.1 ⟨0, Nat.zero_lt_succ s'⟩
              have h2 := hp₀τ.2.2.1 ⟨0, Nat.zero_lt_succ s'⟩
              simpa using h1.trans h2.symm
          refine ⟨hx1, hx2, ?_⟩
          intro z hz
          obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hz
          dsimp only [collideSeq]
          by_cases h1 : idx.val < s₁ + 1
          · simp only [h1, ↓reduceDIte]
            have h0eq : p₀.1^[idx.val] p₀.2.1 = p.1^[idx.val] p.2.1 :=
              (hp₀τ.1 ⟨idx.val, h1⟩).trans (hpτ.1 ⟨idx.val, h1⟩).symm
            rw [h0eq, ← Function.iterate_succ_apply' p.1 idx.val p.2.1,
              ← h0eq, ← Function.iterate_succ_apply' p₀.1 idx.val p₀.2.1]
            by_cases h1' : idx.val + 1 < s₁ + 1
            · exact (hpτ.1 ⟨idx.val + 1, h1'⟩).trans (hp₀τ.1 ⟨idx.val + 1, h1'⟩).symm
            · have heq : idx.val + 1 = s₁ + 1 := by omega
              rw [Nat.succ_eq_add_one, heq]; exact hy_eq
          · by_cases h2 : idx.val < s₁ + 1 + (s₂ + 1)
            · simp only [h1, h2, ↓reduceDIte]
              set j := idx.val - (s₁ + 1)
              have hj : j < s₂ + 1 := by omega
              have h0eq : p₀.1^[j] p₀.2.2 = p.1^[j] p.2.2 :=
                (hp₀τ.2.1 ⟨j, hj⟩).trans (hpτ.2.1 ⟨j, hj⟩).symm
              rw [h0eq, ← Function.iterate_succ_apply' p.1 j p.2.2,
                ← h0eq, ← Function.iterate_succ_apply' p₀.1 j p₀.2.2]
              by_cases hj' : j + 1 < s₂ + 1
              · exact (hpτ.2.1 ⟨j + 1, hj'⟩).trans (hp₀τ.2.1 ⟨j + 1, hj'⟩).symm
              · have heq : j + 1 = s₂ + 1 := by omega
                rw [Nat.succ_eq_add_one, heq, hp'.2.1, (Finset.mem_filter.mp hp₀G).2.2.1]
                exact hy_eq
            · simp only [h1, h2, ↓reduceDIte]
              set k := idx.val - (s₁ + s₂ + 2)
              have hk : k < s := by omega
              have h0eq : p₀.1^[k] (p₀.1^[s₁ + 1] p₀.2.1) = p.1^[k] (p.1^[s₁ + 1] p.2.1) :=
                (hp₀τ.2.2.1 ⟨k, hk⟩).trans (hpτ.2.2.1 ⟨k, hk⟩).symm
              rw [h0eq, ← Function.iterate_succ_apply' p.1 k _,
                ← h0eq, ← Function.iterate_succ_apply' p₀.1 k _]
              by_cases hk' : k + 1 < s
              · exact (hpτ.2.2.1 ⟨k + 1, hk'⟩).trans (hp₀τ.2.2.1 ⟨k + 1, hk'⟩).symm
              · have heq : k + 1 = s := by omega
                rw [Nat.succ_eq_add_one, heq]
                exact hpτ.2.2.2.trans hp₀τ.2.2.2.symm
        let res : {p // p ∈ fib τ} → ({z : Fin N // z ∈ Finset.univ \ S} → Fin N) :=
          fun p z => p.1.1 z.1
        have hres_inj : Function.Injective res := by
          intro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
          obtain ⟨hx1₁, hx2₁, hf₁⟩ := hagree p₁ hp₁
          obtain ⟨hx1₂, hx2₂, hf₂⟩ := hagree p₂ hp₂
          apply Subtype.ext
          refine Prod.ext ?_ (Prod.ext (hx1₁.trans hx1₂.symm) (hx2₁.trans hx2₂.symm))
          funext z
          by_cases hz : z ∈ S
          · exact (hf₁ z hz).trans (hf₂ z hz).symm
          · exact congrFun heq ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩⟩
        have hle := Fintype.card_le_of_injective res hres_inj
        rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hcompl] at hle
        exact hle
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    have hnat : GoodP.card ≤ N ^ (s₁ + 1) * N ^ (s₂ + 1) * (N - d) ^ s * d * N ^ (N - K) := by
      calc GoodP.card ≤ (Finset.univ.biUnion fib).card := Finset.card_le_card hcov
        _ ≤ ∑ τ : Tup, (fib τ).card := Finset.card_biUnion_le
        _ ≤ ∑ _τ : Tup, N ^ (N - K) := Finset.sum_le_sum (fun τ _ => hfib_le τ)
        _ = Fintype.card Tup * N ^ (N - K) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ = N ^ (s₁ + 1) * N ^ (s₂ + 1) * (N - d) ^ s * d * N ^ (N - K) := by
            simp only [Tup, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hUcard, hDcard]
            ring
    unfold unifProb
    change (GoodP.card : ℝ) / _ ≤ _
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    have hreal : (GoodP.card : ℝ) ≤
        (N : ℝ) ^ (s₁ + 1) * (N : ℝ) ^ (s₂ + 1) * ((N - d : ℕ) : ℝ) ^ s * (d : ℝ) * (N : ℝ) ^ (N - K) := by
      exact_mod_cast hnat
    have hdiv := div_le_div_of_nonneg_right hreal
      (show (0 : ℝ) ≤ ((N ^ N * (N * N) : ℕ) : ℝ) by positivity)
    refine le_trans hdiv ?_
    have hsub : 1 - (d : ℝ) / (N : ℝ) = ((N - d : ℕ) : ℝ) / (N : ℝ) := by
      rw [Nat.cast_sub hd]; field_simp [hNpos.ne']
    rw [hsub, div_pow]
    push_cast
    have hpow : (N : ℝ) ^ N = (N : ℝ) ^ (s₁ + 1) * (N : ℝ) ^ (s₂ + 1) * (N : ℝ) ^ s * (N : ℝ) ^ (N - K) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1; omega
    rw [hpow]
    field_simp [hNpos.ne']
    exact le_rfl
  · have hempty : GoodP = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hle := Fintype.card_le_of_injective _ (Finset.mem_filter.mp hp).2.1
      rw [Fintype.card_fin, Fintype.card_fin] at hle
      omega
    unfold unifProb
    change (GoodP.card : ℝ) / _ ≤ _
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    have hdN : (d : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hd)
    have : 0 ≤ 1 - (d : ℝ) / (N : ℝ) := by linarith
    positivity

private lemma geom_tail_sum (θ : ℝ) :
    ∀ R : ℕ, ∑ s ∈ Finset.range R, (1 - θ) ^ s * θ = 1 - (1 - θ) ^ R := by
  intro R
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma prob_pair_trailsCollideAt_le {N d t : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ N) :
    unifProb (fun p : (Fin N → Fin N) × Fin N × Fin N =>
      ∃ u v : Fin N, trailsCollideAt d t p.1 p.2.1 p.2.2 u v) ≤
      (1 / (N : ℝ)) * ∑ s₁ ∈ Finset.range t, ∑ s₂ ∈ Finset.range t,
        (1 - (1 - (d : ℝ) / (N : ℝ)) ^ (t - max s₁ s₂)) := by
  have hN : 1 ≤ N := le_trans hd1 hdN
  -- Union bound over `(s₁, s₂, s)`.
  have hcov : Finset.univ.filter (fun p : (Fin N → Fin N) × Fin N × Fin N =>
        ∃ u v : Fin N, trailsCollideAt d t p.1 p.2.1 p.2.2 u v) ⊆
      (Finset.range t).biUnion (fun s₁ =>
        (Finset.range t).biUnion (fun s₂ =>
          (Finset.range (t - max s₁ s₂)).biUnion (fun s =>
            Finset.univ.filter (collideAtSteps (N := N) d s₁ s₂ s)))) := by
    intro p hp
    obtain ⟨u, v, hcol⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨s₁, hs₁, s₂, hs₂, s, hs, hstep⟩ := trailsCollideAt_implies_collideAtSteps hcol
    exact Finset.mem_biUnion.mpr ⟨s₁, hs₁, Finset.mem_biUnion.mpr ⟨s₂, hs₂,
      Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep⟩⟩⟩⟩
  have hcard_le :
      (Finset.univ.filter (fun p : (Fin N → Fin N) × Fin N × Fin N =>
        ∃ u v : Fin N, trailsCollideAt d t p.1 p.2.1 p.2.2 u v)).card ≤
      ∑ s₁ ∈ Finset.range t, ∑ s₂ ∈ Finset.range t, ∑ s ∈ Finset.range (t - max s₁ s₂),
        (Finset.univ.filter (collideAtSteps (N := N) d s₁ s₂ s)).card := by
    refine le_trans (Finset.card_le_card hcov) ?_
    refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun s₁ _ => ?_))
    refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun s₂ _ => Finset.card_biUnion_le))
  unfold unifProb
  have hdiv : ((Finset.univ.filter (fun p : (Fin N → Fin N) × Fin N × Fin N =>
        ∃ u v : Fin N, trailsCollideAt d t p.1 p.2.1 p.2.2 u v)).card : ℝ) /
        (Fintype.card ((Fin N → Fin N) × Fin N × Fin N) : ℝ) ≤
      ∑ s₁ ∈ Finset.range t, ∑ s₂ ∈ Finset.range t, ∑ s ∈ Finset.range (t - max s₁ s₂),
        unifProb (collideAtSteps (N := N) d s₁ s₂ s) := by
    have hcast : ((Finset.univ.filter (fun p : (Fin N → Fin N) × Fin N × Fin N =>
        ∃ u v : Fin N, trailsCollideAt d t p.1 p.2.1 p.2.2 u v)).card : ℝ) ≤
        ∑ s₁ ∈ Finset.range t, ∑ s₂ ∈ Finset.range t, ∑ s ∈ Finset.range (t - max s₁ s₂),
          ((Finset.univ.filter (collideAtSteps (N := N) d s₁ s₂ s)).card : ℝ) := by
      exact_mod_cast hcard_le
    have hthis := div_le_div_of_nonneg_right hcast
      (Nat.cast_nonneg (Fintype.card ((Fin N → Fin N) × Fin N × Fin N)))
    simp_rw [Finset.sum_div] at hthis
    exact hthis
  have hdiv' : unifProb (fun p : (Fin N → Fin N) × Fin N × Fin N =>
        ∃ u v : Fin N, trailsCollideAt d t p.1 p.2.1 p.2.2 u v) ≤
      ∑ s₁ ∈ Finset.range t, ∑ s₂ ∈ Finset.range t, ∑ s ∈ Finset.range (t - max s₁ s₂),
        unifProb (collideAtSteps (N := N) d s₁ s₂ s) := by
    convert hdiv using 1
    unfold unifProb
    congr 2
    exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
  refine le_trans hdiv' ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun s₁ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun s₂ _ => ?_)
  calc ∑ s ∈ Finset.range (t - max s₁ s₂), unifProb (collideAtSteps (N := N) d s₁ s₂ s)
      ≤ ∑ s ∈ Finset.range (t - max s₁ s₂),
          (1 / (N : ℝ)) * (1 - (d : ℝ) / (N : ℝ)) ^ s * ((d : ℝ) / (N : ℝ)) :=
        Finset.sum_le_sum (fun s _ => unifProb_collideAtSteps_le hN hdN)
    _ = (1 / (N : ℝ)) * ∑ s ∈ Finset.range (t - max s₁ s₂),
          (1 - (d : ℝ) / (N : ℝ)) ^ s * ((d : ℝ) / (N : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun _ _ => by ring)
    _ = (1 / (N : ℝ)) * (1 - (1 - (d : ℝ) / (N : ℝ)) ^ (t - max s₁ s₂)) := by
        rw [geom_tail_sum]

private lemma card_pairs_lt (m : ℕ) :
    (Finset.univ.filter (fun q : Fin m × Fin m => q.1 < q.2)).card = m.choose 2 := by
  let S := Finset.univ.filter (fun q : Fin m × Fin m => q.1 < q.2)
  have hS : S.card = ∑ j : Fin m, j.val := by
    rw [Finset.card_filter]
    have h1 : (Finset.univ : Finset (Fin m × Fin m)) = Finset.univ ×ˢ Finset.univ :=
      (Finset.univ_product_univ).symm
    rw [h1, Finset.sum_product_right]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.card_filter]
    let e : {i : Fin m // i ∈ Finset.univ.filter (fun i : Fin m => i < j)} ≃ Fin j.val :=
      { toFun := fun i => ⟨i.1.val, (Finset.mem_filter.mp i.2).2⟩
        invFun := fun k => ⟨⟨k.val, lt_trans k.isLt j.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => by ext; rfl
        right_inv := fun ⟨_, _⟩ => by ext; rfl }
    have hc := Fintype.card_congr e
    rw [Fintype.card_coe, Fintype.card_fin] at hc
    exact hc
  rw [hS, Fin.sum_univ_eq_sum_range (fun k => k)]
  clear hS S
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show (m + 1).choose 2 = m.choose 1 + m.choose 2 from Nat.choose_succ_succ m 1,
      Nat.choose_one_right]
    ring

private lemma prob_fixed_pair_eq {N d m t : ℕ} (hN : 1 ≤ N) {i j : Fin m} (hij : i ≠ j) :
    unifProb (fun p : (Fin N → Fin N) × (Fin m → Fin N) =>
      ∃ u v : Fin N, trailsCollideAt d t p.1 (p.2 i) (p.2 j) u v) =
    unifProb (fun p : (Fin N → Fin N) × Fin N × Fin N =>
      ∃ u v : Fin N, trailsCollideAt d t p.1 p.2.1 p.2.2 u v) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let Rest := {k : Fin m // k ≠ i ∧ k ≠ j} → Fin N
  let e : ((Fin N → Fin N) × (Fin m → Fin N)) ≃
      (((Fin N → Fin N) × Fin N × Fin N) × Rest) :=
    { toFun := fun ⟨f, x⟩ => ⟨⟨f, x i, x j⟩, fun k => x k.1⟩
      invFun := fun ⟨⟨f, a, b⟩, r⟩ =>
        ⟨f, fun k => if hki : k = i then a else if hkj : k = j then b else r ⟨k, hki, hkj⟩⟩
      left_inv := fun ⟨f, x⟩ => by
        refine Prod.ext rfl ?_
        funext k
        by_cases hki : k = i
        · subst hki; simp
        · by_cases hkj : k = j
          · subst hkj; simp [hki]
          · simp [hki, hkj]
      right_inv := fun ⟨⟨f, a, b⟩, r⟩ => by
        refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) ?_
        · simp
        · simp [hij.symm]
        · funext ⟨k, hki, hkj⟩
          simp [hki, hkj] }
  let P : ((Fin N → Fin N) × Fin N × Fin N) → Prop :=
    fun p => ∃ u v : Fin N, trailsCollideAt d t p.1 p.2.1 p.2.2 u v
  let efilt : {p : (Fin N → Fin N) × (Fin m → Fin N) //
      p ∈ Finset.univ.filter (fun p => P (p.1, p.2 i, p.2 j))} ≃
      ({q // q ∈ Finset.univ.filter P} × Rest) :=
    { toFun := fun ⟨p, hp⟩ =>
        ⟨⟨(e p).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩, (e p).2⟩
      invFun := fun ⟨⟨q, hq⟩, r⟩ =>
        ⟨e.symm (q, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h1 : (e (e.symm (q, r))).1 = q := by rw [e.apply_symm_apply]
          change P (e (e.symm (q, r))).1
          rw [h1]
          exact (Finset.mem_filter.mp hq).2⟩⟩
      left_inv := fun ⟨p, _⟩ => Subtype.ext (e.symm_apply_apply p)
      right_inv := fun ⟨⟨q, _⟩, r⟩ => by
        dsimp only
        have h := e.apply_symm_apply (q, r)
        refine Prod.ext (Subtype.ext (congrArg (fun x : (((Fin N → Fin N) × Fin N × Fin N) × Rest) => x.1) h))
          (congrArg (fun x : (((Fin N → Fin N) × Fin N × Fin N) × Rest) => x.2) h) }
  have hc_filt := Fintype.card_congr efilt
  have hc_all := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_coe] at hc_filt
  have hR_pos : (0 : ℝ) < (Fintype.card Rest : ℝ) := by
    have : 0 < Fintype.card Rest := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact Nat.pow_pos hN
    exact_mod_cast this
  unfold unifProb
  have heq_main :
      ((Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin m → Fin N) => P (p.1, p.2 i, p.2 j))).card : ℝ) /
        (Fintype.card ((Fin N → Fin N) × (Fin m → Fin N)) : ℝ) =
      ((Finset.univ.filter P).card : ℝ) /
        (Fintype.card ((Fin N → Fin N) × Fin N × Fin N) : ℝ) := by
    rw [hc_filt, hc_all, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
    field_simp [hR_pos.ne']
  convert heq_main using 2
  · congr 1; exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
  · congr 1; exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

private lemma bernoulli_one_sub_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ∀ k : ℕ, 1 - (1 - θ) ^ k ≤ (k : ℝ) * θ := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have hpow : (1 - θ) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    push_cast
    nlinarith

private lemma sum_max_sub_eq_sq_sum :
    ∀ t : ℕ, (∑ s₁ ∈ Finset.range t, ∑ s₂ ∈ Finset.range t, ((t - max s₁ s₂ : ℕ) : ℝ)) =
      (t : ℝ) * ((t : ℝ) + 1) * (2 * (t : ℝ) + 1) / 6 := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have hsplit :
        (∑ s₁ ∈ Finset.range (t + 1), ∑ s₂ ∈ Finset.range (t + 1), ((t + 1 - max s₁ s₂ : ℕ) : ℝ)) =
        (∑ s₁ ∈ Finset.range t, ∑ s₂ ∈ Finset.range t, ((t - max s₁ s₂ : ℕ) : ℝ)) + ((t + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.sum_range_succ]
      have hinner : ∀ s₁ ∈ Finset.range t,
          (∑ s₂ ∈ Finset.range (t + 1), ((t + 1 - max s₁ s₂ : ℕ) : ℝ)) =
            (∑ s₂ ∈ Finset.range t, ((t - max s₁ s₂ : ℕ) : ℝ)) + (t : ℝ) + 1 := by
        intro s₁ hs₁
        have hs₁t : s₁ < t := Finset.mem_range.mp hs₁
        rw [Finset.sum_range_succ]
        have hlast : t + 1 - max s₁ t = 1 := by omega
        rw [hlast, Nat.cast_one]
        have hsum_add :
            ∑ s₂ ∈ Finset.range t, ((t + 1 - max s₁ s₂ : ℕ) : ℝ) =
              ∑ s₂ ∈ Finset.range t, (((t - max s₁ s₂ : ℕ) : ℝ) + 1) := by
          refine Finset.sum_congr rfl (fun s₂ hs₂ => ?_)
          have hs₂t : s₂ < t := Finset.mem_range.mp hs₂
          have heq : t + 1 - max s₁ s₂ = (t - max s₁ s₂) + 1 := by omega
          rw [heq, Nat.cast_add, Nat.cast_one]
        rw [hsum_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, mul_one]
      have hlast_row : ∑ s₂ ∈ Finset.range (t + 1), ((t + 1 - max t s₂ : ℕ) : ℝ) = (t : ℝ) + 1 := by
        have h1 : ∀ s₂ ∈ Finset.range (t + 1), ((t + 1 - max t s₂ : ℕ) : ℝ) = 1 := by
          intro s₂ hs₂
          have hs₂t : s₂ < t + 1 := Finset.mem_range.mp hs₂
          have : t + 1 - max t s₂ = 1 := by omega
          rw [this, Nat.cast_one]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        push_cast; ring
      rw [hlast_row]
      push_cast; ring
    rw [hsplit, ih]
    push_cast; ring

/-- **Theorem 4 (conjunct 2).** Small-probability parallel DP collision union bound. -/
theorem parallel_dp_collision_union_bound (N d m t : ℕ) (hd1 : 1 ≤ d) (hdN : d ≤ N) (_ht : 1 ≤ t) :
    unifProb (fun p : (Fin N → Fin N) × (Fin m → Fin N) =>
      ∃ i j : Fin m, i ≠ j ∧ ∃ u v : Fin N, trailsCollideAt d t p.1 (p.2 i) (p.2 j) u v) ≤
      ((m.choose 2 : ℕ) : ℝ) * (1 / (N : ℝ)) *
        ∑ s₁ ∈ Finset.range t, ∑ s₂ ∈ Finset.range t, (1 - (1 - (d : ℝ) / (N : ℝ)) ^ (t - max s₁ s₂)) ∧
    ((m.choose 2 : ℕ) : ℝ) * (1 / (N : ℝ)) *
        ∑ s₁ ∈ Finset.range t, ∑ s₂ ∈ Finset.range t, (1 - (1 - (d : ℝ) / (N : ℝ)) ^ (t - max s₁ s₂)) ≤
      ((m.choose 2 : ℕ) : ℝ) * ((d : ℝ) / (N : ℝ) ^ 2) *
        ((t : ℝ) * ((t : ℝ) + 1) * (2 * (t : ℝ) + 1) / 6) := by
  have hN : 1 ≤ N := le_trans hd1 hdN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  constructor
  · let Pairs := Finset.univ.filter (fun q : Fin m × Fin m => q.1 < q.2)
    have hcov : Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin m → Fin N) =>
          ∃ i j : Fin m, i ≠ j ∧ ∃ u v : Fin N, trailsCollideAt d t p.1 (p.2 i) (p.2 j) u v) ⊆
        Pairs.biUnion (fun q => Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin m → Fin N) =>
          ∃ u v : Fin N, trailsCollideAt d t p.1 (p.2 q.1) (p.2 q.2) u v)) := by
      intro p hp
      obtain ⟨i, j, hij, u, v, hcol⟩ := (Finset.mem_filter.mp hp).2
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, v, hcol⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, u, trailsCollideAt_symm.mpr hcol⟩⟩
    have hcard_le :
        (Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin m → Fin N) =>
          ∃ i j : Fin m, i ≠ j ∧ ∃ u v : Fin N, trailsCollideAt d t p.1 (p.2 i) (p.2 j) u v)).card ≤
        ∑ q ∈ Pairs, (Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin m → Fin N) =>
          ∃ u v : Fin N, trailsCollideAt d t p.1 (p.2 q.1) (p.2 q.2) u v)).card :=
      le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
    have hprob_le :
        unifProb (fun p : (Fin N → Fin N) × (Fin m → Fin N) =>
          ∃ i j : Fin m, i ≠ j ∧ ∃ u v : Fin N, trailsCollideAt d t p.1 (p.2 i) (p.2 j) u v) ≤
        ∑ q ∈ Pairs, unifProb (fun p : (Fin N → Fin N) × (Fin m → Fin N) =>
          ∃ u v : Fin N, trailsCollideAt d t p.1 (p.2 q.1) (p.2 q.2) u v) := by
      unfold unifProb
      have hcast : ((Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin m → Fin N) =>
          ∃ i j : Fin m, i ≠ j ∧ ∃ u v : Fin N, trailsCollideAt d t p.1 (p.2 i) (p.2 j) u v)).card : ℝ) ≤
          ∑ q ∈ Pairs, ((Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin m → Fin N) =>
            ∃ u v : Fin N, trailsCollideAt d t p.1 (p.2 q.1) (p.2 q.2) u v)).card : ℝ) := by
        exact_mod_cast hcard_le
      have hdiv := div_le_div_of_nonneg_right hcast
        (Nat.cast_nonneg (Fintype.card ((Fin N → Fin N) × (Fin m → Fin N))))
      rw [Finset.sum_div] at hdiv
      convert hdiv using 1
      · congr 2; exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
      · refine Finset.sum_congr rfl (fun q _ => ?_)
        congr 2; exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
    have hconst :
        ∑ q ∈ Pairs, unifProb (fun p : (Fin N → Fin N) × (Fin m → Fin N) =>
          ∃ u v : Fin N, trailsCollideAt d t p.1 (p.2 q.1) (p.2 q.2) u v) =
        ((m.choose 2 : ℕ) : ℝ) * unifProb (fun p : (Fin N → Fin N) × Fin N × Fin N =>
          ∃ u v : Fin N, trailsCollideAt d t p.1 p.2.1 p.2.2 u v) := by
      have hterm : ∀ q ∈ Pairs,
          unifProb (fun p : (Fin N → Fin N) × (Fin m → Fin N) =>
            ∃ u v : Fin N, trailsCollideAt d t p.1 (p.2 q.1) (p.2 q.2) u v) =
          unifProb (fun p : (Fin N → Fin N) × Fin N × Fin N =>
            ∃ u v : Fin N, trailsCollideAt d t p.1 p.2.1 p.2.2 u v) := by
        intro q hq
        exact prob_fixed_pair_eq hN (ne_of_lt (Finset.mem_filter.mp hq).2)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_pairs_lt m]
    rw [hconst] at hprob_le
    calc unifProb (fun p : (Fin N → Fin N) × (Fin m → Fin N) =>
            ∃ i j : Fin m, i ≠ j ∧ ∃ u v : Fin N, trailsCollideAt d t p.1 (p.2 i) (p.2 j) u v)
        ≤ ((m.choose 2 : ℕ) : ℝ) * unifProb (fun p : (Fin N → Fin N) × Fin N × Fin N =>
            ∃ u v : Fin N, trailsCollideAt d t p.1 p.2.1 p.2.2 u v) := hprob_le
      _ ≤ ((m.choose 2 : ℕ) : ℝ) * ((1 / (N : ℝ)) *
            ∑ s₁ ∈ Finset.range t, ∑ s₂ ∈ Finset.range t, (1 - (1 - (d : ℝ) / (N : ℝ)) ^ (t - max s₁ s₂))) :=
          mul_le_mul_of_nonneg_left (prob_pair_trailsCollideAt_le hd1 hdN) (Nat.cast_nonneg _)
      _ = ((m.choose 2 : ℕ) : ℝ) * (1 / (N : ℝ)) *
            ∑ s₁ ∈ Finset.range t, ∑ s₂ ∈ Finset.range t, (1 - (1 - (d : ℝ) / (N : ℝ)) ^ (t - max s₁ s₂)) := by
          ring
  · have hθ0 : (0 : ℝ) ≤ (d : ℝ) / (N : ℝ) := by positivity
    have hθ1 : (d : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hdN)
    have hsum_le :
        ∑ s₁ ∈ Finset.range t, ∑ s₂ ∈ Finset.range t, (1 - (1 - (d : ℝ) / (N : ℝ)) ^ (t - max s₁ s₂)) ≤
        ((d : ℝ) / (N : ℝ)) * ((t : ℝ) * ((t : ℝ) + 1) * (2 * (t : ℝ) + 1) / 6) := by
      calc ∑ s₁ ∈ Finset.range t, ∑ s₂ ∈ Finset.range t, (1 - (1 - (d : ℝ) / (N : ℝ)) ^ (t - max s₁ s₂))
          ≤ ∑ s₁ ∈ Finset.range t, ∑ s₂ ∈ Finset.range t, (((t - max s₁ s₂ : ℕ) : ℝ) * ((d : ℝ) / (N : ℝ))) :=
            Finset.sum_le_sum (fun s₁ _ => Finset.sum_le_sum (fun s₂ _ =>
              bernoulli_one_sub_le hθ0 hθ1 (t - max s₁ s₂)))
        _ = ((d : ℝ) / (N : ℝ)) * ∑ s₁ ∈ Finset.range t, ∑ s₂ ∈ Finset.range t, ((t - max s₁ s₂ : ℕ) : ℝ) := by
            simp_rw [← Finset.sum_mul]
            ring
        _ = ((d : ℝ) / (N : ℝ)) * ((t : ℝ) * ((t : ℝ) + 1) * (2 * (t : ℝ) + 1) / 6) := by
            rw [sum_max_sub_eq_sq_sum t]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ ((m.choose 2 : ℕ) : ℝ) * (1 / (N : ℝ)) by positivity)
    refine le_trans hmul ?_
    have heq : ((m.choose 2 : ℕ) : ℝ) * (1 / (N : ℝ)) *
        (((d : ℝ) / (N : ℝ)) * ((t : ℝ) * ((t : ℝ) + 1) * (2 * (t : ℝ) + 1) / 6)) =
        ((m.choose 2 : ℕ) : ℝ) * ((d : ℝ) / (N : ℝ) ^ 2) *
          ((t : ℝ) * ((t : ℝ) + 1) * (2 * (t : ℝ) + 1) / 6) := by
      field_simp [hNpos.ne']
    exact le_of_eq heq

end
end VowParallelCollision
