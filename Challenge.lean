/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Rigorous Theory of van Oorschot–Wiener Parallel Collision Search

Nine theorems across four milestones (M1–M4) on parallel distinguished-point (DP) single-collision
and golden-collision search in the uniform random-function model (`f : Fin N → Fin N`), exact
analyses of defined continuum/branching/CTMC models, and a polynomial-map transfer lemma
(sharing `unifProb` and adapting `polyMap` and Thm 9(ii) from `quotient-rho-mixing-lean`):
- **M1 (Thms 1–2):** Classical rooted Cayley forest counts `k(k+m)^{m-1}` and finite Abel
  identities (not yet in Mathlib), exact finite-`N` DP ancestor-tree laws (single & golden pair),
  and the finite-`N` `S_N`-symmetry identity.
- **M2 (Thms 3–4):** Exact Step-1 non-DP cycle trapping `p_trap(N, d)`, explicit `N/d^2` ceiling,
  quantitative Schulte-Geers phase transition, non-asymptotic small-probability parallel DP
  collision bounds, and exact two-regime / cubic limits of the continuous parallel hazard model
  `hazardWallTime` (`√(πN/2)/m + 1/θ` and `Γ(4/3)(6N/(θm^2))^{1/3}`).
- **M3 (Thms 5–6):** First rigorous finite-`N` bounds for symmetric Static Fill-`w`-then-Probe
  (`SFP`) yielding `expWork / pGold = O(N^{3/2}/√w)`, finite-`N` algorithmic bridge and continuum
  limit of the idealized `SFP` census `sfpFiniteYield`, exact algebraic minimum `3√6/4` at
  `(√(2/3), 1)`, and certified numeric anchor `sfpAlphaCollect (107/100) (220/100) < 15665/10000`.
- **M4 (Thms 7–9):** Classical Borel`(1-θ)` and Step-1 DP basin moments, Inverse-Gaussian
  `IG(1, c₁²)` slot traffic, `χ²₁` masking-tree model `tSidePGF`, 3-state CTMC single-slot
  total-collision equivalence (`totOW = totKF`), strict `OW > KF` first-hit dominance and Jensen
  amplification, first rigorous finite-`N` `O(N^{3/2}/√w)` bound for symmetric literal
  Direct-Mapped Always-Overwrite vOW 1999, and `polyMap` `q`-trail transfer lemma (`q * L ≤ t`).
-/

@[expose] public section

namespace VowParallelCollision

open scoped BigOperators Classical
noncomputable section

def unifProb {α : Type*} [Fintype α] (P : α → Prop) : ℝ := ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ)
def unifExpect {α : Type*} [Fintype α] (X : α → ℝ) : ℝ := (∑ a : α, X a) / (Fintype.card α : ℝ)
def abelTerm (m k : ℕ) : ℕ := if m = 0 then 1 else k * (k + m) ^ (m - 1)
def forestStep {m k : ℕ} (p : Fin m → Fin (m + k)) (x : Fin (m + k)) : Fin (m + k) := if h : x.val < m then p ⟨x.val, h⟩ else x
def isRootedForest {m k : ℕ} (p : Fin m → Fin (m + k)) : Prop :=
  ∀ x : Fin m, ∃ t : ℕ, m ≤ ((forestStep p)^[t] ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right m k)⟩).val
def nonDPAnc {N : ℕ} (d : ℕ) (f : Fin N → Fin N) (u : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun x => ∃ t : ℕ, (∀ i < t, d ≤ (f^[i] x).val) ∧ f^[t] x = u)
def branchAnc {N : ℕ} (d : ℕ) (f : Fin N → Fin N) (u v : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun x => ∃ t : ℕ, (∀ i < t, d ≤ (f^[i] x).val ∧ f^[i] x ≠ u ∧ f^[i] x ≠ v) ∧ f^[t] x = u)
def singleTreeProb (N d k : ℕ) : ℝ :=
  let M := N - d; (((M - 1).choose (k - 1) * k ^ (k - 2) * (N - k) ^ (M - k) : ℕ) : ℝ) / ((N : ℝ) ^ (M - 1))
def jointTreeProb (N d k₁ k₂ : ℕ) : ℝ :=
  let M := N - d
  (((M - 2).choose (k₁ - 1) * (M - 1 - k₁).choose (k₂ - 1) * k₁ ^ (k₁ - 2) * k₂ ^ (k₂ - 2) * (N - k₁ - k₂) ^ (M - k₁ - k₂) : ℕ) : ℝ) /
    ((N : ℝ) ^ (M - 2))
def isTrapped {N : ℕ} (d : ℕ) (f : Fin N → Fin N) (x₀ : Fin N) : Prop := ∀ t : ℕ, 1 ≤ t → d ≤ (f^[t] x₀).val
def pTrapFormula (N d : ℕ) : ℝ :=
  let pA : ℝ := ∑ k ∈ Finset.Icc 1 (N - d), (∏ j ∈ Finset.Icc 1 (k - 1), (((N - d - j : ℕ) : ℝ) / (N : ℝ))) * ((k : ℝ) / (N : ℝ))
  let pB : ℝ := ∑ k ∈ Finset.Icc 2 (N - d + 1), (∏ j ∈ Finset.Icc 1 (k - 1), (((N - d - j + 1 : ℕ) : ℝ) / (N : ℝ))) * (((k - 1 : ℕ) : ℝ) / (N : ℝ))
  (((N - d : ℕ) : ℝ) / (N : ℝ)) * pA + ((d : ℝ) / (N : ℝ)) * pB
def trailLen {N : ℕ} (d : ℕ) (f : Fin N → Fin N) : ℕ → Fin N → ℕ
  | 0, _ => 0
  | L + 1, x => if (f x).val < d then 1 else 1 + trailLen d f L (f x)
def trailHitsDP {N : ℕ} (d L : ℕ) (f : Fin N → Fin N) (x : Fin N) : Prop := 1 ≤ L ∧ (f^[trailLen d f L x] x).val < d
def trailsCollideAt {N : ℕ} (d L : ℕ) (f : Fin N → Fin N) (x₁ x₂ u v : Fin N) : Prop :=
  trailHitsDP d L f x₁ ∧ trailHitsDP d L f x₂ ∧ f^[trailLen d f L x₁] x₁ = f^[trailLen d f L x₂] x₂ ∧
  u ≠ v ∧ f u = f v ∧ (∃ t₁ < trailLen d f L x₁, f^[t₁] x₁ = u) ∧ (∃ t₂ < trailLen d f L x₂, f^[t₂] x₂ = v)
def hazardLambda (m N θ t : ℝ) : ℝ := (m ^ 2 / N) * (t ^ 2 / 2 - t / θ + (1 - Real.exp (-θ * t)) / θ ^ 2)
def hazardWallTime (m N θ : ℝ) : ℝ := ∫ t in Set.Ioi (0 : ℝ), Real.exp (-hazardLambda m N θ t)
def dimlessWallTime (ρ : ℝ) : ℝ := ∫ u in Set.Ioi (0 : ℝ), Real.exp (-ρ ^ 2 * (u ^ 2 / 2 - u + 1 - Real.exp (-u)))
def sfpDetects {N d L w K₂ : ℕ} (f : Fin N → Fin N) (x₁ : Fin w → Fin N) (x₂ : Fin K₂ → Fin N) (u v : Fin N) : Prop :=
  (∃ i j : Fin w, i ≠ j ∧ trailsCollideAt d L f (x₁ i) (x₁ j) u v) ∨
  (∃ (i : Fin w) (j : Fin K₂), trailsCollideAt d L f (x₁ i) (x₂ j) u v ∨ trailsCollideAt d L f (x₂ j) (x₁ i) u v)
def sfpCollectWork {N d L w K₂ : ℕ} (f : Fin N → Fin N) (x₁ : Fin w → Fin N) (x₂ : Fin K₂ → Fin N) : ℝ :=
  (∑ i : Fin w, (trailLen d f L (x₁ i) : ℝ)) + (∑ j : Fin K₂, (trailLen d f L (x₂ j) : ℝ))
def sfpTreeHitProb (N w K₂ k₁ k₂ : ℕ) : ℝ :=
  let qa : ℝ := 1 - (k₁ : ℝ) / (N : ℝ); let qb : ℝ := 1 - (k₂ : ℝ) / (N : ℝ); let qab : ℝ := 1 - ((k₁ + k₂ : ℕ) : ℝ) / (N : ℝ)
  1 - qab ^ w - (qb ^ w - qab ^ w) * qb ^ K₂ - (qa ^ w - qab ^ w) * qa ^ K₂
def sfpFiniteYield (N d w K₂ : ℕ) : ℝ :=
  ((N : ℝ) / (2 * (w : ℝ))) * ∑ k₁ ∈ Finset.Icc 1 (N - d - 1), ∑ k₂ ∈ Finset.Icc 1 (N - d - k₁),
    jointTreeProb N d k₁ k₂ * sfpTreeHitProb N w K₂ k₁ k₂
def phiSFP (s : ℝ) : ℝ := Real.sqrt (1 + 2 * s) - 1
def sfpDistYield (c₁ β : ℝ) : ℝ := (c₁ ^ 2 / 2) * (2 * phiSFP (1 / c₁ ^ 2) * phiSFP (β / c₁ ^ 2) - (phiSFP (1 / c₁ ^ 2)) ^ 2)
def sfpAlphaCollect (c₁ β : ℝ) : ℝ := (β / c₁) / (2 * sfpDistYield c₁ β)
def borelPMF (θ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else Real.exp (-(1 - θ) * (k : ℝ)) * ((1 - θ) * (k : ℝ)) ^ (k - 1) / (k.factorial : ℝ)
def borelPGF (θ z : ℝ) : ℝ := ∑' k : ℕ, borelPMF θ k * z ^ k
def step1BasinPMF (θ : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), borelPMF θ (k + 1) *
    (Real.exp (-θ * ((k + 1 : ℕ) : ℝ)) * (θ * ((k + 1 : ℕ) : ℝ)) ^ (n - k) / ((n - k).factorial : ℝ))
def step1BasinPGF (θ z : ℝ) : ℝ := ∑' n : ℕ, step1BasinPMF θ n * z ^ n
def igDensity (c₁ x : ℝ) : ℝ := (c₁ / Real.sqrt (2 * Real.pi * x ^ 3)) * Real.exp (-c₁ ^ 2 * (x - 1) ^ 2 / (2 * x))
def tSidePGF (θ z : ℝ) : ℝ := ∑' m : ℕ, θ * (1 - θ) ^ m * (borelPGF θ z / z) ^ (m + 1)
def owCTMC (la lb lo : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := ![![-(la + lb), lo, lo], ![la, -(lb + lo), 0], ![lb, 0, -(la + lo)]]
def owFullCTMC (la lb lo : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := ![![-(la + lb), lo, lo], ![la, -(lb + lo), la], ![lb, lb, -(la + lo)]]
def pHitOW (β la lb lo : ℝ) : ℝ := 1 - ∑ i : Fin 3, (NormedSpace.exp (β • owCTMC la lb lo)) i 0
def pHitKF (β la lb lo : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..β, (la * Real.exp (-(la + lb + lo) * t) * (1 - Real.exp (-lb * (β - t))) +
    lb * Real.exp (-(la + lb + lo) * t) * (1 - Real.exp (-la * (β - t))))
def totColKernel (β x : ℝ) : ℝ := (1 / x) * (β - (1 - Real.exp (-x * β)) / x)
def owDetects {N d L w K : ℕ} (f : Fin N → Fin N) (x₀ : Fin K → Fin N) (u v : Fin N) : Prop :=
  ∃ i k : Fin K, i < k ∧ (trailsCollideAt d L f (x₀ i) (x₀ k) u v ∨ trailsCollideAt d L f (x₀ i) (x₀ k) v u) ∧
    ∀ j : Fin K, i < j → j < k → trailHitsDP d L f (x₀ j) →
      (f^[trailLen d f L (x₀ j)] (x₀ j)).val % w ≠ (f^[trailLen d f L (x₀ i)] (x₀ i)).val % w
def owCollectWork {N d L K : ℕ} (f : Fin N → Fin N) (x₀ : Fin K → Fin N) : ℝ := ∑ i : Fin K, (trailLen d f L (x₀ i) : ℝ)
def polyMap {F : Type*} [CommRing F] {t : ℕ} (c : Fin t → F) (x : F) : F := ∑ j : Fin t, c j * x ^ j.val

/-- **Theorem 1 (M1).** Classical rooted Cayley forest cardinality `k(k+m)^{m-1}` (via `abelTerm`),
its `k = 1` Cayley specialization `n^{n-2}` (kept explicitly to expose `ℕ`-truncation `1^(1-2) = 1`
at `n = 1`), and finite Abel sum identities. -/
theorem cayley_forest_and_abel_identities :
    (∀ m k : ℕ, (Finset.univ.filter (isRootedForest (m := m) (k := k))).card = abelTerm m k) ∧
    (∀ n : ℕ, 1 ≤ n → (Finset.univ.filter (isRootedForest (m := n - 1) (k := 1))).card = n ^ (n - 2)) ∧
    (∀ m x y : ℕ, ∑ j ∈ Finset.range (m + 1), m.choose j * abelTerm j x * abelTerm (m - j) y = abelTerm m (x + y)) ∧
    (∀ N d : ℕ, 1 ≤ d → d < N → let M := N - d
      ∑ k ∈ Finset.Icc 1 M, (M - 1).choose (k - 1) * k ^ (k - 2) * (N - k) ^ (M - k) = N ^ (M - 1)) ∧
    (∀ N d : ℕ, 1 ≤ d → d + 2 ≤ N → let M := N - d
      ∑ k₁ ∈ Finset.Icc 1 (M - 1), ∑ k₂ ∈ Finset.Icc 1 (M - k₁),
        (M - 2).choose (k₁ - 1) * (M - 1 - k₁).choose (k₂ - 1) * k₁ ^ (k₁ - 2) * k₂ ^ (k₂ - 2) * (N - k₁ - k₂) ^ (M - k₁ - k₂) =
        N ^ (M - 2)) := by sorry

/-- **Theorem 2 (M1).** Exact single and golden-pair DP ancestor-tree laws (`y.val < d` is necessary
for `nonDPAnc`; `branchAnc` removes it) and finite-`N` Golden-Collision Symmetry Identity
(equivariance alone suffices; `(1/2) ∑_{u,v}` counts unordered pairs when `det` is symmetric). -/
theorem dp_ancestor_tree_exact_laws_and_symmetry :
    (∀ {N d : ℕ}, 1 ≤ d → d < N → ∀ (u : Fin N), d ≤ u.val → ∀ k : ℕ, 1 ≤ k → k ≤ N - d →
      unifProb (fun f : Fin N → Fin N => (nonDPAnc d f u).card = k) = singleTreeProb N d k) ∧
    (∀ {N d : ℕ}, 1 ≤ d → d + 2 ≤ N → ∀ (u v y : Fin N), u ≠ v → d ≤ u.val → d ≤ v.val → y.val < d →
      ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → 1 ≤ k₂ → k₁ + k₂ ≤ N - d →
        let Fyy := Finset.univ.filter (fun f : Fin N → Fin N => f u = y ∧ f v = y)
        ((Fyy.filter (fun f => (nonDPAnc d f u).card = k₁ ∧ (nonDPAnc d f v).card = k₂)).card : ℝ) / (Fyy.card : ℝ) =
          jointTreeProb N d k₁ k₂) ∧
    (∀ {N d : ℕ}, 1 ≤ d → d + 2 ≤ N → ∀ (u v : Fin N), u ≠ v → d ≤ u.val → d ≤ v.val →
      ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → 1 ≤ k₂ → k₁ + k₂ ≤ N - d →
        let Fcol := Finset.univ.filter (fun f : Fin N → Fin N => f u = f v)
        ((Fcol.filter (fun f => (branchAnc d f u v).card = k₁ ∧ (branchAnc d f v u).card = k₂)).card : ℝ) / (Fcol.card : ℝ) =
          jointTreeProb N d k₁ k₂) ∧
    (∀ {N : ℕ}, 2 ≤ N → ∀ (det : (Fin N → Fin N) → Fin N → Fin N → ℝ),
      (∀ f u v, det f u v ≠ 0 → u ≠ v ∧ f u = f v) →
      (∀ (σ : Equiv.Perm (Fin N)) f u v, det (fun x => σ (f (σ.symm x))) (σ u) (σ v) = det f u v) →
      ∀ (u₀ v₀ : Fin N), u₀ ≠ v₀ →
        let Fcol := Finset.univ.filter (fun f : Fin N → Fin N => f u₀ = f v₀)
        unifExpect (fun f : Fin N → Fin N => (1 / 2 : ℝ) * ∑ u : Fin N, ∑ v : Fin N, det f u v) =
          (((N : ℝ) - 1) / 2) * ((∑ f ∈ Fcol, det f u₀ v₀) / (Fcol.card : ℝ))) := by sorry

/-- **Theorem 3 (M2).** Exact Step-1 non-DP cycle trapping `p_trap(N, d)`, explicit `N/d^2` ceiling
(asymptotic sharpness `ratio → 1⁻` is a numerical remark, not formalized; see `PAPER.md`),
quantitative Schulte-Geers lower bound, and continuum limit. -/
theorem non_dp_cycle_trapping_exact_and_phase_transition :
    (∀ N d : ℕ, 1 ≤ N → d ≤ N → unifProb (fun p : (Fin N → Fin N) × Fin N => isTrapped d p.1 p.2) = pTrapFormula N d) ∧
    (∀ N d : ℕ, 1 ≤ d → d ≤ N → pTrapFormula N d ≤ (N : ℝ) / (d : ℝ) ^ 2) ∧
    (∀ N d : ℕ, 1 ≤ N → d ≤ N → 1 - Real.sqrt (Real.pi / 2) * ((d : ℝ) / Real.sqrt (N : ℝ)) - 2 * (d : ℝ) / (N : ℝ) ≤ pTrapFormula N d) ∧
    (∀ (c : ℝ) (d : ℕ → ℕ), 0 < c → (∀ᶠ N in Filter.atTop, d N ≤ N) →
      Filter.Tendsto (fun N : ℕ => (d N : ℝ) / Real.sqrt (N : ℝ)) Filter.atTop (nhds c) →
      Filter.Tendsto (fun N : ℕ => pTrapFormula N (d N)) Filter.atTop (nhds (∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-c * u - u ^ 2 / 2))) ∧
      (∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-c * u - u ^ 2 / 2)) = 1 - c * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-c * u - u ^ 2 / 2)) := by sorry

/-- **Theorem 4 (M2).** Non-asymptotic trail bounds, small-probability parallel DP collision union
bound (non-vacuous for `m^2 d t^3 ≪ N^2`), and exact two-regime / cubic-speedup limits of the
defined continuous parallel hazard model (`hazardWallTime`, `dimlessWallTime`). -/
theorem parallel_single_dp_hazard_and_cubic_regime :
    (∀ N d L : ℕ, 1 ≤ d → d ≤ N → 1 ≤ L →
      pTrapFormula N d ≤ unifProb (fun p : (Fin N → Fin N) × Fin N => ¬ trailHitsDP d L p.1 p.2) ∧
      unifProb (fun p : (Fin N → Fin N) × Fin N => ¬ trailHitsDP d L p.1 p.2) ≤ pTrapFormula N d + (1 - (d : ℝ) / (N : ℝ)) ^ L ∧
      unifExpect (fun p : (Fin N → Fin N) × Fin N => (trailLen d p.1 L p.2 : ℝ)) ≤ ((N : ℝ) / (d : ℝ)) * (1 + (L : ℝ) / (d : ℝ))) ∧
    (∀ N d m t : ℕ, 1 ≤ d → d ≤ N → 1 ≤ t →
      unifProb (fun p : (Fin N → Fin N) × (Fin m → Fin N) =>
        ∃ i j : Fin m, i ≠ j ∧ ∃ u v : Fin N, trailsCollideAt d t p.1 (p.2 i) (p.2 j) u v) ≤
        ((m.choose 2 : ℕ) : ℝ) * (1 / (N : ℝ)) * ∑ s₁ ∈ Finset.range t, ∑ s₂ ∈ Finset.range t, (1 - (1 - (d : ℝ) / (N : ℝ)) ^ (t - max s₁ s₂)) ∧
      ((m.choose 2 : ℕ) : ℝ) * (1 / (N : ℝ)) * ∑ s₁ ∈ Finset.range t, ∑ s₂ ∈ Finset.range t, (1 - (1 - (d : ℝ) / (N : ℝ)) ^ (t - max s₁ s₂)) ≤
        ((m.choose 2 : ℕ) : ℝ) * ((d : ℝ) / (N : ℝ) ^ 2) * ((t : ℝ) * ((t : ℝ) + 1) * (2 * (t : ℝ) + 1) / 6)) ∧
    (∀ m N θ : ℝ, 0 < m → 0 < N → 0 < θ →
      (∀ t : ℝ, 0 ≤ t → (∫ s in (0 : ℝ)..t, (m ^ 2 * s / N) * (1 - Real.exp (-θ * (t - s)))) = hazardLambda m N θ t) ∧
      hazardWallTime m N θ = (1 / θ) * dimlessWallTime (m / (θ * Real.sqrt N))) ∧
    Filter.Tendsto (fun ρ : ℝ => dimlessWallTime ρ - Real.sqrt (Real.pi / 2) / ρ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
    Filter.Tendsto (fun ρ : ℝ => (ρ ^ 2 / 6) ^ ((1 : ℝ) / 3) * dimlessWallTime ρ) Filter.atTop (nhds (Real.Gamma (4 / 3))) ∧
    (∀ ρ : ℝ, 4 ≤ ρ → dimlessWallTime ρ < 1) := by sorry

/-- **Theorem 5 (M3).** First rigorous finite-`N` bounds for symmetric Static Fill-`w`-then-Probe
(`SFP`), conditioned on `f u = f v`: two-sided `pGold` bounds (upper bound informative for `w ≪ N`,
specifically `2w(w+2K₂) < d^2`, i.e. `w < N/18` in the corollary regime) and `O(N^{3/2}/√w)` work/collision. -/
theorem finite_N_golden_sfp_rigorous_bounds {N d L w K₂ : ℕ}
    (hw : 1 ≤ w) (hK₂ : 1 ≤ K₂) (hd_lo : 8 * N ≤ d ^ 2) (hd_hi : 4 * d ≤ N) (hL : 6 * N ≤ d * L)
    (u v : Fin N) (huv : u ≠ v) (hu : d ≤ u.val) (hv : d ≤ v.val) :
    let Fcol := Finset.univ.filter (fun f : Fin N → Fin N => f u = f v)
    let pGold : ℝ :=
      ((Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin w → Fin N) × (Fin K₂ → Fin N) =>
        p.1 u = p.1 v ∧ sfpDetects (d := d) (L := L) p.1 p.2.1 p.2.2 u v)).card : ℝ) / ((Fcol.card : ℝ) * (N : ℝ) ^ (w + K₂))
    let r₁ : ℝ := (w : ℝ) * (N : ℝ) / (8 * (d : ℝ) ^ 2); let r₂ : ℝ := (K₂ : ℝ) * (N : ℝ) / (8 * (d : ℝ) ^ 2)
    let expWork : ℝ :=
      (∑ p ∈ Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin w → Fin N) × (Fin K₂ → Fin N) => p.1 u = p.1 v),
        sfpCollectWork (d := d) (L := L) p.1 p.2.1 p.2.2) / ((Fcol.card : ℝ) * (N : ℝ) ^ (w + K₂))
    (1 / 2048 : ℝ) * ((d : ℝ) / (N : ℝ)) ^ 2 * (r₁ / (1 + r₁)) * (r₂ / (1 + r₂)) ≤ pGold ∧
    pGold ≤ 2 * (w : ℝ) * ((w : ℝ) + 2 * (K₂ : ℝ)) / (d : ℝ) ^ 2 ∧
    expWork ≤ ((w : ℝ) + (K₂ : ℝ)) * ((N : ℝ) / (d : ℝ)) * (1 + 2 * (L : ℝ) / (d : ℝ)) ∧
    (w * N ≤ d ^ 2 → d ^ 2 ≤ 16 * w * N → w ≤ K₂ → K₂ ≤ 4 * w → d * L ≤ 24 * N →
      expWork / pGold ≤ (10 ^ 7 : ℝ) * (N : ℝ) * Real.sqrt (N : ℝ) / Real.sqrt (w : ℝ)) := by sorry

/-- **Theorem 6 (M3).** Algorithmic bridge (the common `N/(2w)` factor matches `sfpFiniteYield`'s
normalization) and continuum limit of the idealized (no-cutoff, non-DP-start, DP-image) `SFP`
census `sfpFiniteYield`, exact algebraic minimum `3√6/4` at `c₁ = √(2/3)`, and certified numeric
anchor `sfpAlphaCollect (107/100) (220/100) < 15665/10000`. -/
theorem sfp_continuum_closed_form_and_algebraic_optima :
    (∀ {N d L w K₂ : ℕ}, 1 ≤ d → d + 2 ≤ N → N - d ≤ L → 1 ≤ w →
      ∀ (u v y : Fin N), u ≠ v → d ≤ u.val → d ≤ v.val → y.val < d →
        let Fyy := Finset.univ.filter (fun f : Fin N → Fin N => f u = y ∧ f v = y)
        sfpFiniteYield N d w K₂ ≤ ((N : ℝ) / (2 * (w : ℝ))) *
          (((Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin w → Fin N) × (Fin K₂ → Fin N) =>
            p.1 u = y ∧ p.1 v = y ∧ sfpDetects (d := d) (L := L) p.1 p.2.1 p.2.2 u v)).card : ℝ) /
            ((Fyy.card : ℝ) * (N : ℝ) ^ (w + K₂)))) ∧
    (∀ (c₁ β : ℝ) (N d w K₂ : ℕ → ℕ), 0 < c₁ → 1 ≤ β →
      (∀ᶠ n in Filter.atTop, 1 ≤ w n ∧ 1 ≤ d n ∧ d n + 2 ≤ N n) →
      Filter.Tendsto (fun n => (w n : ℝ)) Filter.atTop Filter.atTop →
      Filter.Tendsto (fun n => (d n : ℝ) / (N n : ℝ)) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n => (d n : ℝ) / Real.sqrt ((w n : ℝ) * (N n : ℝ))) Filter.atTop (nhds c₁) →
      Filter.Tendsto (fun n => ((w n + K₂ n : ℕ) : ℝ) / (w n : ℝ)) Filter.atTop (nhds β) →
      Filter.Tendsto (fun n => sfpFiniteYield (N n) (d n) (w n) (K₂ n)) Filter.atTop (nhds (sfpDistYield c₁ β))) ∧
    (∀ c₁ : ℝ, 0 < c₁ → 3 * Real.sqrt 6 / 4 ≤ sfpAlphaCollect c₁ 1 ∧ (sfpAlphaCollect c₁ 1 = 3 * Real.sqrt 6 / 4 ↔ c₁ = Real.sqrt (2 / 3))) ∧
    sfpAlphaCollect (107 / 100) (220 / 100) < 15665 / 10000 := by sorry

/-- **Theorem 7 (M4).** Classical Borel`(1-θ)` & Step-1 DP basin moments (`E[S^2] = (1+2θ-θ^2)/θ^3`),
Inverse-Gaussian `IG(1, c₁²)` hash-slot traffic limit, and `χ²₁` limit of the `tSidePGF` model. -/
theorem borel_inverse_gaussian_slot_traffic_and_chi2_tside :
    (∀ θ : ℝ, 0 < θ → θ < 1 →
      (∑' k : ℕ, borelPMF θ k) = 1 ∧ (∑' k : ℕ, (k : ℝ) * borelPMF θ k) = 1 / θ ∧ (∑' k : ℕ, (k : ℝ) ^ 2 * borelPMF θ k) = 1 / θ ^ 3 ∧
      (∀ z : ℝ, 0 ≤ z → z ≤ 1 → borelPGF θ z = z * Real.exp ((1 - θ) * (borelPGF θ z - 1))) ∧
      (∑' n : ℕ, step1BasinPMF θ n) = 1 ∧ (∑' n : ℕ, (n : ℝ) * step1BasinPMF θ n) = 1 / θ ∧
      (∑' n : ℕ, (n : ℝ) ^ 2 * step1BasinPMF θ n) = (1 + 2 * θ - θ ^ 2) / θ ^ 3 ∧
      (∀ z : ℝ, 0 < z → z ≤ 1 → step1BasinPGF θ z = borelPGF θ (z * Real.exp (θ * (z - 1))) / z) ∧
      (∀ s : ℝ, 0 ≤ s → θ * (Real.sqrt (1 + 2 * s) - 1) - s * θ ^ 2 ≤ 1 - borelPGF θ (Real.exp (-s * θ ^ 2)) ∧
        1 - borelPGF θ (Real.exp (-s * θ ^ 2)) ≤ θ * (Real.sqrt (1 + 2 * s) - 1))) ∧
    (∀ (c₁ : ℝ), 0 < c₁ →
      (∀ (θ : ℕ → ℝ) (M : ℕ → ℕ), (∀ᶠ n in Filter.atTop, 0 < θ n ∧ θ n < 1) → Filter.Tendsto θ Filter.atTop (nhds 0) →
        Filter.Tendsto (fun n => (M n : ℝ) * θ n) Filter.atTop (nhds (c₁ ^ 2)) → ∀ s : ℝ, 0 ≤ s →
          Filter.Tendsto (fun n => (borelPGF (θ n) (Real.exp (-s * θ n / (M n : ℝ)))) ^ (M n))
            Filter.atTop (nhds (Real.exp (-c₁ ^ 2 * (Real.sqrt (1 + 2 * s / c₁ ^ 2) - 1)))) ∧
          Filter.Tendsto (fun n => (step1BasinPGF (θ n) (Real.exp (-s * θ n / (M n : ℝ)))) ^ (M n))
            Filter.atTop (nhds (Real.exp (-c₁ ^ 2 * (Real.sqrt (1 + 2 * s / c₁ ^ 2) - 1))))) ∧
      (∀ s : ℝ, 0 ≤ s → (∫ x in Set.Ioi (0 : ℝ), igDensity c₁ x * Real.exp (-s * x)) = Real.exp (-c₁ ^ 2 * (Real.sqrt (1 + 2 * s / c₁ ^ 2) - 1))) ∧
      (∫ x in Set.Ioi (0 : ℝ), x * igDensity c₁ x) = 1 ∧ (∫ x in Set.Ioi (0 : ℝ), (x - 1) ^ 2 * igDensity c₁ x) = 1 / c₁ ^ 2) ∧
    (∀ s : ℝ, 0 ≤ s →
      Filter.Tendsto (fun θ : ℝ => tSidePGF θ (Real.exp (-s * θ ^ 2))) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / Real.sqrt (1 + 2 * s))) ∧
      (∫ x in Set.Ioi (0 : ℝ), (1 / Real.sqrt (2 * Real.pi * x)) * Real.exp (-x / 2) * Real.exp (-s * x)) = 1 / Real.sqrt (1 + 2 * s)) := by sorry

/-- **Theorem 8 (M4).** Analysis of the 3-state CTMC model of a single hash slot: closed-form
`pHitKF`, exact `OW`/`KF` total-collision equivalence (`totOW = totKF = 2 la lb · totColKernel`),
strict `OW > KF` first-hit dominance, and strict Jensen amplification under `IG(1, c₁²)` traffic. -/
theorem overwrite_vs_keepfirst_dominance_and_jensen_amplification :
    (∀ β la lb lo : ℝ, 0 < β → 0 < la → 0 < lb → 0 < lo →
      let Λ := la + lb + lo
      let totOW := ∫ t in (0 : ℝ)..β, (lb * (NormedSpace.exp (t • owFullCTMC la lb lo)) 1 0 + la * (NormedSpace.exp (t • owFullCTMC la lb lo)) 2 0)
      let totKF := ∫ t in (0 : ℝ)..β, (lb * (la / Λ) * (1 - Real.exp (-Λ * t)) + la * (lb / Λ) * (1 - Real.exp (-Λ * t)))
      pHitKF β la lb lo =
        (la / Λ) * ((1 - Real.exp (-Λ * β)) - (Λ / (la + lo)) * (Real.exp (-lb * β) - Real.exp (-Λ * β))) +
        (lb / Λ) * ((1 - Real.exp (-Λ * β)) - (Λ / (lb + lo)) * (Real.exp (-la * β) - Real.exp (-Λ * β))) ∧
      totOW = totKF ∧ totKF = 2 * la * lb * totColKernel β Λ ∧
      pHitKF β la lb lo < pHitOW β la lb lo) ∧
    (∀ β u c₁ : ℝ, 0 < β → 0 ≤ u → 0 < c₁ →
      StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun r => totColKernel β (r + u)) ∧
      totColKernel β (1 + u) < ∫ r in Set.Ioi (0 : ℝ), totColKernel β (r + u) * igDensity c₁ r) := by sorry

/-- **Theorem 9 (M4).** (i) First rigorous finite-`N` `O(N^{3/2}/√w)` bound for symmetric literal
Direct-Mapped Always-Overwrite vOW 1999 (`pGoldOW`, `expWork` conditioned on `f u = f v`).
(ii) Transfer lemma: the `q`-trail law equivalence of `quotient-rho-mixing-lean`'s
`gf2_poly_twise_indep_and_qtrail_equiv`, transposed from `φ`-quantized orbit rho-steps to direct
iteration of a degree-`<t` polynomial self-map `polyMap` (`q * L ≤ t`). -/
theorem finite_N_vow_overwrite_and_poly_trail_equiv :
    (∀ {N d L w K : ℕ}, 1 ≤ w → 2 ≤ K → 8 * N ≤ d ^ 2 → 4 * d ≤ N → 6 * N ≤ d * L →
      ∀ (u v : Fin N), u ≠ v → d ≤ u.val → d ≤ v.val →
        let Fcol := Finset.univ.filter (fun f : Fin N → Fin N => f u = f v)
        let pGoldOW : ℝ :=
          ((Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin K → Fin N) =>
            p.1 u = p.1 v ∧ owDetects (d := d) (L := L) (w := w) p.1 p.2 u v)).card : ℝ) / ((Fcol.card : ℝ) * (N : ℝ) ^ K)
        let expWork : ℝ :=
          (∑ p ∈ Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin K → Fin N) => p.1 u = p.1 v),
            owCollectWork (d := d) (L := L) p.1 p.2) / ((Fcol.card : ℝ) * (N : ℝ) ^ K)
        (1 / 8192 : ℝ) * ((d : ℝ) / (N : ℝ)) ^ 2 *
          ((K : ℝ) * ((K : ℝ) - 1) * ((N : ℝ) / (8 * (d : ℝ) ^ 2)) ^ 2 /
            (1 + (K : ℝ) * (2 / (w : ℝ) + 20 * (N : ℝ) / (d : ℝ) ^ 2)) ^ 2) ≤ pGoldOW ∧
        expWork ≤ (K : ℝ) * ((N : ℝ) / (d : ℝ)) * (1 + 2 * (L : ℝ) / (d : ℝ)) ∧
        (2 ≤ w → w ≤ K → K ≤ 12 * w → w * N ≤ d ^ 2 → d ^ 2 ≤ 16 * w * N → d * L ≤ 24 * N →
          expWork / pGoldOW ≤ (10 ^ 11 : ℝ) * (N : ℝ) * Real.sqrt (N : ℝ) / Real.sqrt (w : ℝ))) ∧
    (∀ {F : Type*} [Field F] [Fintype F] {q L t : ℕ}, q * L ≤ t → ∀ (τ : Fin q → Fin (L + 1) → F),
      unifProb (fun p : (Fin t → F) × (Fin q → F) => ∀ (i : Fin q) (s : Fin (L + 1)), (polyMap p.1)^[s.val] (p.2 i) = τ i s) =
      unifProb (fun p : (F → F) × (Fin q → F) => ∀ (i : Fin q) (s : Fin (L + 1)), p.1^[s.val] (p.2 i) = τ i s)) := by sorry

end
end VowParallelCollision
