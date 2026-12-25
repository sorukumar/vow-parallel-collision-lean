/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import VowParallelCollision.Defs
public import VowParallelCollision.M4.BorelAndIGTraffic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 3-State CTMC Single-Slot Equivalence, Strict `OW > KF` Dominance & Jensen Amplification

Proves Theorem 8 (`overwrite_vs_keepfirst_dominance_and_jensen_amplification`):
1. Closed-form `pHitKF` via `intervalIntegral`.
2. Exact rank-1 uniformization of `owFullCTMC`, yielding pointwise equality `totOW = totKF`
   and `totKF = 2 * la * lb * totColKernel β Λ`.
3. Exact uniformization of `owCTMC` and weight-preserving gap-rotation injection
   `OWMiss n ↪ KFMiss n` (strict at `n = 4` via `OABA`), proving `pHitKF < pHitOW` for all
   `β, la, lb, lo > 0`.
4. Integral representation `totColKernel β x = ∫ s in 0..β, (β - s) * exp(-x * s)`,
   `StrictConvexOn` on `Ioi 0`, and strict Jensen amplification under `igDensity c₁`.
-/

@[expose] public section

namespace VowParallelCollision

open scoped BigOperators Classical Topology
open Filter MeasureTheory Set
noncomputable section

/-! ### Part 1: Closed-form `pHitKF` -/

lemma pHitKF_closed_form {β la lb lo : ℝ} (_hβ : 0 < β) (hla : 0 < la) (hlb : 0 < lb) (hlo : 0 < lo) :
    let Λ := la + lb + lo
    pHitKF β la lb lo =
      (la / Λ) * ((1 - Real.exp (-Λ * β)) - (Λ / (la + lo)) * (Real.exp (-lb * β) - Real.exp (-Λ * β))) +
      (lb / Λ) * ((1 - Real.exp (-Λ * β)) - (Λ / (lb + lo)) * (Real.exp (-la * β) - Real.exp (-Λ * β))) := by
  intro Λ
  have hsingle : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
      let L := a + b + c
      ∫ t in (0 : ℝ)..β, a * Real.exp (-L * t) * (1 - Real.exp (-b * (β - t))) =
        (a / L) * ((1 - Real.exp (-L * β)) - (L / (a + c)) * (Real.exp (-b * β) - Real.exp (-L * β))) := by
    intro a b c ha hb hc L
    have hL : 0 < L := by dsimp only [L]; linarith
    have hac : 0 < a + c := by linarith
    let F : ℝ → ℝ := fun t =>
      -(a / L) * Real.exp (-L * t) + (a / (a + c)) * Real.exp (-b * β - (a + c) * t)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) β,
        HasDerivAt F (a * Real.exp (-L * t) * (1 - Real.exp (-b * (β - t)))) t := by
      intro t _
      have hd1 : HasDerivAt (fun x : ℝ => -L * x) (-L) t :=
        ((hasDerivAt_id' t).const_mul (-L)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun x : ℝ => -b * β - (a + c) * x) (-(a + c)) t :=
        ((hasDerivAt_const t (-b * β)).sub ((hasDerivAt_id' t).const_mul (a + c))).congr_deriv (by ring)
      have hF : HasDerivAt F (-(a / L) * (Real.exp (-L * t) * (-L)) +
          (a / (a + c)) * (Real.exp (-b * β - (a + c) * t) * (-(a + c)))) t :=
        (hd1.exp.const_mul (-(a / L))).add (hd2.exp.const_mul (a / (a + c)))
      refine hF.congr_deriv ?_
      have hexp : Real.exp (-L * t) * Real.exp (-b * (β - t)) = Real.exp (-b * β - (a + c) * t) := by
        rw [← Real.exp_add]; congr 1; dsimp only [L]; ring
      rw [mul_sub, mul_one, mul_assoc, hexp]
      field_simp [hL.ne', hac.ne']; ring
    have hint : IntervalIntegrable (fun t : ℝ => a * Real.exp (-L * t) * (1 - Real.exp (-b * (β - t))))
        volume (0 : ℝ) β := by
      refine Continuous.intervalIntegrable ?_ _ _
      exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
        (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    have harg : -b * β - (a + c) * β = -L * β := by dsimp only [L]; ring
    rw [harg, mul_zero, mul_zero, sub_zero, Real.exp_zero]
    field_simp [hL.ne', hac.ne']; ring
  unfold pHitKF
  have hint1 : IntervalIntegrable (fun t : ℝ => la * Real.exp (-Λ * t) * (1 - Real.exp (-lb * (β - t))))
      volume (0 : ℝ) β := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))))
  have hint2 : IntervalIntegrable (fun t : ℝ => lb * Real.exp (-Λ * t) * (1 - Real.exp (-la * (β - t))))
      volume (0 : ℝ) β := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))))
  have h1 := hsingle la lb lo hla hlb hlo
  have h2 := hsingle lb la lo hlb hla hlo
  have hLcomm : lb + la + lo = Λ := by dsimp only [Λ]; ring
  rw [hLcomm] at h2
  have hadd := intervalIntegral.integral_add hint1 hint2
  dsimp only [Λ] at hadd h1 h2 ⊢
  rw [hadd, h1, h2]

/-! ### Part 2: Exact rank-1 uniformization of `owFullCTMC` and `totOW = totKF` -/

set_option backward.isDefEq.respectTransparency false in
private lemma matrix_exp_hasSum (A : Matrix (Fin 3) (Fin 3) ℝ) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ : ℝ) • A ^ n) (NormedSpace.exp A) := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.exp_series_hasSum_exp' A

private lemma exp_smul_one_fin3 (c : ℝ) :
    NormedSpace.exp (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = Real.exp c • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have h1 := matrix_exp_hasSum (c • (1 : Matrix (Fin 3) (Fin 3) ℝ))
  have h2 : HasSum (fun n : ℕ => (c ^ n / (n.factorial : ℝ)) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (Real.exp c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
    have hs : HasSum (fun n : ℕ => c ^ n / (n.factorial : ℝ)) (Real.exp c) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp c
    exact hs.smul_const _
  refine h1.unique (h2.congr_fun fun n => ?_)
  rw [smul_pow, one_pow, smul_smul, div_eq_inv_mul]

lemma owFullCTMC_exp_closed_form {la lb lo : ℝ} (hla : 0 < la) (hlb : 0 < lb) (hlo : 0 < lo) (t : ℝ) :
    let Λ := la + lb + lo
    (NormedSpace.exp (t • owFullCTMC la lb lo)) 1 0 = (la / Λ) * (1 - Real.exp (-Λ * t)) ∧
    (NormedSpace.exp (t • owFullCTMC la lb lo)) 2 0 = (lb / Λ) * (1 - Real.exp (-Λ * t)) := by
  intro Λ
  have hΛ : 0 < Λ := by dsimp only [Λ]; linarith
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![![lo, lo, lo], ![la, la, la], ![lb, lb, lb]]
  have hdecomp : t • owFullCTMC la lb lo = (-t * Λ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + t • M := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul];
       simp [owFullCTMC, M, Λ]; try ring)
  have hM2 : M * M = Λ • M := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three];
       simp [M, Λ]; ring)
  have hMpow : ∀ n : ℕ, M ^ (n + 1) = Λ ^ n • M := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, Matrix.smul_mul, hM2, smul_smul, pow_succ]
  have hcomm : Commute ((-t * Λ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (t • M) := by
    simp [Commute, SemiconjBy, smul_smul, mul_comm]
  have hexpM : NormedSpace.exp (t • M) =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) + ((Real.exp (t * Λ) - 1) / Λ) • M := by
    have hhas := matrix_exp_hasSum (t • M)
    have hscalar : HasSum (fun k : ℕ => (t * Λ) ^ (k + 1) / ((k + 1).factorial : ℝ)) (Real.exp (t * Λ) - 1) := by
      have h0 : HasSum (fun n : ℕ => (t * Λ) ^ n / (n.factorial : ℝ)) (Real.exp (t * Λ)) := by
        rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (t * Λ)
      rw [← hasSum_nat_add_iff' 1] at h0
      simpa using h0
    have hscalar_div : HasSum (fun k : ℕ => ((t * Λ) ^ (k + 1) / ((k + 1).factorial : ℝ)) / Λ)
        ((Real.exp (t * Λ) - 1) / Λ) := hscalar.div_const Λ
    have hmat_tail : HasSum (fun k : ℕ => (((k + 1).factorial : ℝ)⁻¹ : ℝ) • (t • M) ^ (k + 1))
        (((Real.exp (t * Λ) - 1) / Λ) • M) := by
      have hsm := hscalar_div.smul_const M
      refine hsm.congr_fun fun k => ?_
      rw [smul_pow, hMpow k, smul_smul, smul_smul]
      congr 1
      have hfac_ne : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
      rw [mul_pow, pow_succ Λ k]
      field_simp [hΛ.ne', hfac_ne]
    rw [← hasSum_nat_add_iff' 1] at hhas
    simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul] at hhas
    have huniq := hhas.unique hmat_tail
    exact eq_add_of_sub_eq' huniq
  rw [hdecomp, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one_fin3, hexpM]
  have hprod : Real.exp (-t * Λ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) *
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) + ((Real.exp (t * Λ) - 1) / Λ) • M) =
      Real.exp (-t * Λ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + ((1 - Real.exp (-Λ * t)) / Λ) • M := by
    rw [mul_add, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    congr 2
    have hexp_cancel : Real.exp (-(Λ * t)) * Real.exp (Λ * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [show -t * Λ = -(Λ * t) by ring, show t * Λ = Λ * t by ring, show -Λ * t = -(Λ * t) by ring]
    field_simp [hΛ.ne']
    linarith [hexp_cancel]
  rw [hprod]
  constructor
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp [M]; ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp [M]; ring

lemma totOW_eq_totKF_and_kernel {β la lb lo : ℝ} (_hβ : 0 < β) (hla : 0 < la) (hlb : 0 < lb) (hlo : 0 < lo) :
    let Λ := la + lb + lo
    let totOW := ∫ t in (0 : ℝ)..β, (lb * (NormedSpace.exp (t • owFullCTMC la lb lo)) 1 0 + la * (NormedSpace.exp (t • owFullCTMC la lb lo)) 2 0)
    let totKF := ∫ t in (0 : ℝ)..β, (lb * (la / Λ) * (1 - Real.exp (-Λ * t)) + la * (lb / Λ) * (1 - Real.exp (-Λ * t)))
    totOW = totKF ∧ totKF = 2 * la * lb * totColKernel β Λ := by
  intro Λ totOW totKF
  have hΛ : 0 < Λ := by dsimp only [Λ]; linarith
  have hOW_eq_KF : totOW = totKF := by
    dsimp only [totOW, totKF]
    refine intervalIntegral.integral_congr fun t _ => ?_
    obtain ⟨h1, h2⟩ := owFullCTMC_exp_closed_form hla hlb hlo t
    dsimp only [Λ] at h1 h2 ⊢
    rw [h1, h2]; ring
  have hKF_eq : totKF = 2 * la * lb * totColKernel β Λ := by
    dsimp only [totKF]
    unfold totColKernel
    let F : ℝ → ℝ := fun t => (2 * la * lb / Λ) * (t + Real.exp (-Λ * t) / Λ)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) β,
        HasDerivAt F (lb * (la / Λ) * (1 - Real.exp (-Λ * t)) + la * (lb / Λ) * (1 - Real.exp (-Λ * t))) t := by
      intro t _
      have hd1 : HasDerivAt (fun x : ℝ => -Λ * x) (-Λ) t :=
        ((hasDerivAt_id' t).const_mul (-Λ)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun x : ℝ => x + Real.exp (-Λ * x) / Λ) (1 - Real.exp (-Λ * t)) t := by
        have h := (hasDerivAt_id' t).add (hd1.exp.div_const Λ)
        refine h.congr_deriv ?_
        field_simp [hΛ.ne']; ring
      exact (hd2.const_mul (2 * la * lb / Λ)).congr_deriv (by ring)
    have hint : IntervalIntegrable
        (fun t : ℝ => lb * (la / Λ) * (1 - Real.exp (-Λ * t)) + la * (lb / Λ) * (1 - Real.exp (-Λ * t)))
        volume (0 : ℝ) β := by
      refine Continuous.intervalIntegrable ?_ _ _
      exact (continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).add
        (continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    rw [mul_zero, Real.exp_zero]
    field_simp [hΛ.ne']; ring
  exact ⟨hOW_eq_KF, hKF_eq⟩

/-! ### Part 3: Strict `OW > KF` first-hit dominance via uniformization & gap-rotation injection -/

private def letRate (la lb lo : ℝ) : Fin 3 → ℝ := ![lo, la, lb]

private def wordWeight (la lb lo : ℝ) {n : ℕ} (w : Fin n → Fin 3) : ℝ :=
  ∏ i : Fin n, letRate la lb lo (w i)

private def isOWMiss {n : ℕ} (w : Fin n → Fin 3) : Prop :=
  ∀ i : Fin n, ∀ h : i.val + 1 < n,
    ¬ ((w i = 1 ∧ w ⟨i.val + 1, h⟩ = 2) ∨ (w i = 2 ∧ w ⟨i.val + 1, h⟩ = 1))

private def isKFMiss {n : ℕ} (w : Fin n → Fin 3) : Prop :=
  (∀ i : Fin n, w i ≠ 1) ∨ (∀ i : Fin n, w i ≠ 2) ∨ (∃ h : 0 < n, w ⟨0, h⟩ = 0)

private def owMissSet (n : ℕ) : Finset (Fin n → Fin 3) :=
  Finset.univ.filter isOWMiss

private def owEndSet (n : ℕ) (s : Fin 3) : Finset (Fin n → Fin 3) :=
  match n with
  | 0 => if s = 0 then Finset.univ else ∅
  | m + 1 => (owMissSet (m + 1)).filter (fun w => w ⟨m, Nat.lt_succ_self m⟩ = s)

private def kfMissSet (n : ℕ) : Finset (Fin n → Fin 3) :=
  Finset.univ.filter isKFMiss

private lemma wordWeight_pos {la lb lo : ℝ} (hla : 0 < la) (hlb : 0 < lb) (hlo : 0 < lo)
    {n : ℕ} (w : Fin n → Fin 3) : 0 < wordWeight la lb lo w := by
  unfold wordWeight
  refine Finset.prod_pos fun i _ => ?_
  generalize w i = c
  fin_cases c <;> simp [letRate, hla, hlb, hlo]

private lemma owStepMatrix_pow_col0 {la lb lo : ℝ} (n : ℕ) :
    let P : Matrix (Fin 3) (Fin 3) ℝ := ![![lo, lo, lo], ![la, la, 0], ![lb, 0, lb]]
    ∀ s : Fin 3, (P ^ n) s 0 = ∑ w ∈ owEndSet n s, wordWeight la lb lo w := by
  intro P
  induction n with
  | zero =>
    intro s
    fin_cases s <;> simp [owEndSet, wordWeight]
  | succ m ih =>
    intro s
    rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_three]
    rw [ih 0, ih 1, ih 2]
    -- Partition `owEndSet (m + 1) s` by the previous state `t ∈ Fin 3` via `Fin.snoc`!
    let snoc_s (w : Fin m → Fin 3) : Fin (m + 1) → Fin 3 := Fin.snoc w s
    have hsnoc_inj : Function.Injective snoc_s := by
      intro w₁ w₂ h
      funext i
      have hi := congrFun h i.castSucc
      simpa [snoc_s] using hi
    have hsnoc_weight : ∀ w : Fin m → Fin 3,
        wordWeight la lb lo (snoc_s w) = letRate la lb lo s * wordWeight la lb lo w := by
      intro w
      unfold wordWeight
      rw [Fin.prod_univ_castSucc]
      simp [snoc_s, mul_comm]
    have hsnoc_mem : ∀ (t : Fin 3) (w : Fin m → Fin 3),
        w ∈ owEndSet m t →
        (snoc_s w ∈ owEndSet (m + 1) s ↔ ¬ ((t = 1 ∧ s = 2) ∨ (t = 2 ∧ s = 1))) := by
      intro t w hw
      cases m with
      | zero =>
        simp only [owEndSet, Finset.mem_filter, Finset.mem_univ, true_and, owMissSet, isOWMiss] at hw ⊢
        have ht0 : t = 0 := by
          by_contra hne; simp [hne] at hw
        subst ht0
        constructor
        · intro _; rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h
        · intro _
          refine ⟨fun i hi => by omega, ?_⟩
          exact Fin.snoc_last (α := fun _ => Fin 3) s w
      | succ k =>
        simp only [owEndSet, owMissSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        obtain ⟨hw_ow, hw_last⟩ := hw
        have hlast_snoc : snoc_s w ⟨k + 1, Nat.lt_succ_self _⟩ = s :=
          Fin.snoc_last (α := fun _ => Fin 3) s w
        have hsnoc_lt : ∀ (j : ℕ) (hj : j < k + 1),
            snoc_s w ⟨j, Nat.lt_succ_of_lt hj⟩ = w ⟨j, hj⟩ := fun j hj =>
          Fin.snoc_castSucc (α := fun _ => Fin 3) s w ⟨j, hj⟩
        constructor
        · rintro ⟨h_ow, _⟩ hbad
          have hstep := h_ow ⟨k, by omega⟩ (by omega : k + 1 < k + 2)
          rw [hsnoc_lt k (Nat.lt_succ_self k), hw_last, hlast_snoc] at hstep
          exact hstep hbad
        · intro hok
          refine ⟨fun i hi => ?_, hlast_snoc⟩
          by_cases hik : i.val < k
          · have h1 : snoc_s w i = w ⟨i.val, by omega⟩ := hsnoc_lt i.val (by omega)
            have h2 : snoc_s w ⟨i.val + 1, hi⟩ = w ⟨i.val + 1, by omega⟩ := hsnoc_lt (i.val + 1) (by omega)
            rw [h1, h2]
            exact hw_ow ⟨i.val, by omega⟩ (by dsimp; omega)
          · have hik_eq : i.val = k := by omega
            have h1 : snoc_s w i = t := by
              have hi_eq : i = ⟨k, by omega⟩ := Fin.ext hik_eq
              rw [hi_eq, hsnoc_lt k (Nat.lt_succ_self k), hw_last]
            have h2 : snoc_s w ⟨i.val + 1, hi⟩ = s := by
              have hi1_eq : (⟨i.val + 1, hi⟩ : Fin (k + 2)) = ⟨k + 1, Nat.lt_succ_self _⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hi1_eq, hlast_snoc]
            rw [h1, h2]
            exact hok
    have hdisj : ∀ t₁ t₂ : Fin 3, t₁ ≠ t₂ → Disjoint (owEndSet m t₁) (owEndSet m t₂) := by
      intro t₁ t₂ hne
      rw [Finset.disjoint_left]
      intro w h1 h2
      cases m with
      | zero =>
        simp only [owEndSet] at h1 h2
        split_ifs at h1 h2 with ht1 ht2 ht2 <;> simp_all
      | succ k =>
        simp only [owEndSet, Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    have himg_sum : ∀ T : Finset (Fin 3),
        (∀ w : Fin (m + 1) → Fin 3, w ∈ owEndSet (m + 1) s ↔
          ∃ t ∈ T, ∃ w' ∈ owEndSet m t, snoc_s w' = w) →
        ∑ w ∈ owEndSet (m + 1) s, wordWeight la lb lo w =
          ∑ t ∈ T, letRate la lb lo s * ∑ w ∈ owEndSet m t, wordWeight la lb lo w := by
      intro T hiff
      have heq : owEndSet (m + 1) s = T.biUnion (fun t => (owEndSet m t).image snoc_s) := by
        ext w
        simp only [Finset.mem_biUnion, Finset.mem_image, hiff]
      rw [heq, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_image (fun a _ b _ h => hsnoc_inj h), Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => hsnoc_weight w
      · intro t₁ _ t₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w h1 h2
        obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨w₂, hw₂, hweq⟩ := Finset.mem_image.mp h2
        have := hsnoc_inj hweq
        subst this
        exact Finset.disjoint_left.mp (hdisj t₁ t₂ hne) hw₁ hw₂
    have hinit_mem : ∀ (w : Fin (m + 1) → Fin 3), w ∈ owEndSet (m + 1) s →
        ∃ t : Fin 3, Fin.init w ∈ owEndSet m t ∧ snoc_s (Fin.init w) = w ∧
          ¬ ((t = 1 ∧ s = 2) ∨ (t = 2 ∧ s = 1)) := by
      intro w hw
      have hsnoc_eq : snoc_s (Fin.init w) = w := by
        have hw_last : w (Fin.last m) = s := (Finset.mem_filter.mp hw).2
        dsimp only [snoc_s]
        rw [← hw_last]
        exact Fin.snoc_init_self w
      cases m with
      | zero =>
        refine ⟨0, ?_, hsnoc_eq, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h⟩
        simp only [owEndSet, ↓reduceIte]; exact Finset.mem_univ _
      | succ k =>
        let t := Fin.init w ⟨k, Nat.lt_succ_self k⟩
        have hinit_ow : isOWMiss (Fin.init w) := by
          intro i hi
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2 i.castSucc (by dsimp; omega)
          simpa [Fin.init] using h1
        have hmem_t : Fin.init w ∈ owEndSet (k + 1) t :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinit_ow⟩, rfl⟩
        have hok := (hsnoc_mem t (Fin.init w) hmem_t).mp (hsnoc_eq.symm ▸ hw)
        exact ⟨t, hmem_t, hsnoc_eq, hok⟩
    fin_cases s
    · -- s = 0
      have hT := himg_sum {0, 1, 2} (fun w => by
        constructor
        · intro hw; obtain ⟨t, ht, hsn, _⟩ := hinit_mem w hw
          refine ⟨t, ?_, Fin.init w, ht, hsn⟩
          fin_cases t <;> simp
        · rintro ⟨t, _, w', hw', rfl⟩
          exact (hsnoc_mem t w' hw').mpr (by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h))
      rw [hT]; simp [P, letRate]; ring
    · -- s = 1
      have hT := himg_sum {0, 1} (fun w => by
        constructor
        · intro hw; obtain ⟨t, ht, hsn, hok⟩ := hinit_mem w hw
          refine ⟨t, ?_, Fin.init w, ht, hsn⟩
          fin_cases t
          · simp
          · simp
          · exfalso; exact hok (Or.inr ⟨rfl, rfl⟩)
        · rintro ⟨t, htT, w', hw', rfl⟩
          refine (hsnoc_mem t w' hw').mpr ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at htT
          rcases htT with rfl | rfl <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp at h1 h2)
      rw [hT]; simp [P, letRate]
    · -- s = 2
      have hT := himg_sum {0, 2} (fun w => by
        constructor
        · intro hw; obtain ⟨t, ht, hsn, hok⟩ := hinit_mem w hw
          refine ⟨t, ?_, Fin.init w, ht, hsn⟩
          fin_cases t
          · simp
          · exfalso; exact hok (Or.inl ⟨rfl, rfl⟩)
          · simp
        · rintro ⟨t, htT, w', hw', rfl⟩
          refine (hsnoc_mem t w' hw').mpr ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at htT
          rcases htT with rfl | rfl <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp at h1 h2)
      rw [hT]; simp [P, letRate]

private lemma sum_owEndSet_eq_owMissSet (la lb lo : ℝ) (n : ℕ) :
    ∑ s : Fin 3, ∑ w ∈ owEndSet n s, wordWeight la lb lo w =
      ∑ w ∈ owMissSet n, wordWeight la lb lo w := by
  cases n with
  | zero =>
    have h0 : owMissSet 0 = Finset.univ := by
      ext w; simp [owMissSet, isOWMiss]
    rw [Fin.sum_univ_three, h0]
    simp [owEndSet]
  | succ m =>
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 3)) (fun s => owEndSet (m + 1) s) := by
      intro s₁ _ s₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← Finset.sum_biUnion hdisj]
    congr 1
    ext w
    simp [owEndSet]

private lemma sum_kfMissSet_eq (la lb lo : ℝ) (n : ℕ) :
    ∑ w ∈ kfMissSet n, wordWeight la lb lo w =
      match n with
      | 0 => 1
      | m + 1 => lo * (la + lb + lo) ^ m + la * (la + lo) ^ m + lb * (lb + lo) ^ m := by
  cases n with
  | zero =>
    have huniv : kfMissSet 0 = Finset.univ := by
      ext w; simp [kfMissSet, isKFMiss]
    rw [huniv]
    simp [wordWeight]
  | succ m =>
    have hsum_all : ∀ (S : Finset (Fin 3)),
        ∑ w ∈ Finset.univ.filter (fun w : Fin m → Fin 3 => ∀ i : Fin m, w i ∈ S),
          wordWeight la lb lo w = (∑ c ∈ S, letRate la lb lo c) ^ m := by
      intro S
      have hfilt : Finset.univ.filter (fun w : Fin m → Fin 3 => ∀ i : Fin m, w i ∈ S) =
          Fintype.piFinset (fun _ : Fin m => S) := by
        ext w; simp [Fintype.mem_piFinset]
      rw [hfilt]
      unfold wordWeight
      rw [← Finset.prod_univ_sum]
      simp [Finset.prod_const]
    -- Partition `kfMissSet (m + 1)` by `w 0 ∈ {0, 1, 2}` via `Fin.cons`.
    let K0 := (kfMissSet (m + 1)).filter (fun w => w 0 = 0)
    let K1 := (kfMissSet (m + 1)).filter (fun w => w 0 = 1)
    let K2 := (kfMissSet (m + 1)).filter (fun w => w 0 = 2)
    have hpart : kfMissSet (m + 1) = K0 ∪ (K1 ∪ K2) := by
      ext w
      simp only [K0, K1, K2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hw
        generalize hw0 : w 0 = c
        fin_cases c
        · exact Or.inl ⟨hw, rfl⟩
        · exact Or.inr (Or.inl ⟨hw, rfl⟩)
        · exact Or.inr (Or.inr ⟨hw, rfl⟩)
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    have hd0 : Disjoint K0 (K1 ∪ K2) := by
      rw [Finset.disjoint_left]; intro w h0 h12
      have hw0 := (Finset.mem_filter.mp h0).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have := (Finset.mem_filter.mp h1).2; rw [hw0] at this; cases this
      · have := (Finset.mem_filter.mp h2).2; rw [hw0] at this; cases this
    have hd12 : Disjoint K1 K2 := by
      rw [Finset.disjoint_left]; intro w h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      rw [h1'] at h2'; cases h2'
    rw [hpart, Finset.sum_union hd0, Finset.sum_union hd12]
    have hcons_sum : ∀ (c : Fin 3) (S : Finset (Fin 3)) (K : Finset (Fin (m + 1) → Fin 3)),
        (∀ w : Fin (m + 1) → Fin 3, w ∈ K ↔ w 0 = c ∧ ∀ j : Fin m, w j.succ ∈ S) →
        ∑ w ∈ K, wordWeight la lb lo w = letRate la lb lo c * (∑ x ∈ S, letRate la lb lo x) ^ m := by
      intro c S K hK
      have heq : K = (Finset.univ.filter (fun u : Fin m → Fin 3 => ∀ j : Fin m, u j ∈ S)).image (Fin.cons c) := by
        ext w
        simp only [hK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hw0, hws⟩
          refine ⟨Fin.tail w, fun j => hws j, ?_⟩
          rw [← hw0]; exact Fin.cons_self_tail w
        · rintro ⟨u, hu, rfl⟩
          exact ⟨by simp, fun j => by simpa using hu j⟩
      rw [heq, Finset.sum_image (fun u₁ _ u₂ _ h => by
        funext j; have := congrFun h j.succ; simpa using this)]
      have hwt : ∀ u : Fin m → Fin 3, wordWeight la lb lo (Fin.cons c u) = letRate la lb lo c * wordWeight la lb lo u := by
        intro u; unfold wordWeight; rw [Fin.prod_univ_succ]; simp
      simp_rw [hwt, ← Finset.mul_sum, hsum_all S]
    have hK0 : ∑ w ∈ K0, wordWeight la lb lo w = lo * (la + lb + lo) ^ m := by
      have h := hcons_sum 0 Finset.univ K0 (fun w => by
        simp only [K0, kfMissSet, isKFMiss, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => ⟨h.2, fun _ => trivial⟩
        · rintro ⟨hw0, _⟩; exact ⟨Or.inr (Or.inr ⟨Nat.zero_lt_succ m, hw0⟩), hw0⟩)
      rw [h]
      simp only [letRate, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hK1 : ∑ w ∈ K1, wordWeight la lb lo w = la * (la + lo) ^ m := by
      have h := hcons_sum 1 {0, 1} K1 (fun w => by
        simp only [K1, kfMissSet, isKFMiss, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hmiss, hw0⟩
          refine ⟨hw0, fun j => ?_⟩
          rcases hmiss with hno1 | hno2 | ⟨_, h0⟩
          · exact absurd hw0 (hno1 0)
          · have hne2 := hno2 j.succ
            generalize w j.succ = x at hne2 ⊢
            fin_cases x <;> simp_all
          · change w 0 = 0 at h0; rw [hw0] at h0; cases h0
        · rintro ⟨hw0, hws⟩
          refine ⟨Or.inr (Or.inl fun i => ?_), hw0⟩
          refine Fin.cases ?_ (fun j => ?_) i
          · rw [hw0]; decide
          · have := hws j; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h | h <;> rw [h] <;> decide)
      rw [h]
      simp only [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), letRate,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hK2 : ∑ w ∈ K2, wordWeight la lb lo w = lb * (lb + lo) ^ m := by
      have h := hcons_sum 2 {0, 2} K2 (fun w => by
        simp only [K2, kfMissSet, isKFMiss, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hmiss, hw0⟩
          refine ⟨hw0, fun j => ?_⟩
          rcases hmiss with hno1 | hno2 | ⟨_, h0⟩
          · have hne1 := hno1 j.succ
            generalize w j.succ = x at hne1 ⊢
            fin_cases x <;> simp_all
          · exact absurd hw0 (hno2 0)
          · change w 0 = 0 at h0; rw [hw0] at h0; cases h0
        · rintro ⟨hw0, hws⟩
          refine ⟨Or.inl fun i => ?_, hw0⟩
          refine Fin.cases ?_ (fun j => ?_) i
          · rw [hw0]; decide
          · have := hws j; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h | h <;> rw [h] <;> decide)
      rw [h]
      simp only [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), letRate,
        Matrix.cons_val_zero, Matrix.cons_val]
      ring
    rw [hK0, hK1, hK2]; ring

/-- Gap-rotation permutation on `Fin n` moving index `q - 1` to `0`, shifting `0..q-2` up by `1`,
and fixing `q..n-1`. -/
private def rotIdx {n : ℕ} (q : ℕ) (hq : 1 ≤ q) (hqn : q < n) : Equiv.Perm (Fin n) where
  toFun j :=
    if h0 : j.val = 0 then ⟨q - 1, by omega⟩
    else if hlt : j.val < q then ⟨j.val - 1, by omega⟩
    else j
  invFun i :=
    if hq1 : i.val = q - 1 then ⟨0, by omega⟩
    else if hlt : i.val < q - 1 then ⟨i.val + 1, by omega⟩
    else i
  left_inv j := by
    apply Fin.ext
    by_cases h0 : j.val = 0
    · simp [h0]
    · by_cases hlt : j.val < q
      · have hne : ¬ (j.val - 1 = q - 1) := by omega
        have hlt2 : j.val - 1 < q - 1 := by omega
        simp only [h0, hlt, hne, hlt2, ↓reduceDIte]
        omega
      · have hne : ¬ (j.val = q - 1) := by omega
        have hlt2 : ¬ (j.val < q - 1) := by omega
        simp [h0, hlt, hne, hlt2]
  right_inv i := by
    apply Fin.ext
    by_cases hq1 : i.val = q - 1
    · simp [hq1]
    · by_cases hlt : i.val < q - 1
      · have hne0 : ¬ (i.val + 1 = 0) := by omega
        have hlt2 : i.val + 1 < q := by omega
        simp only [hq1, hlt, hne0, hlt2, ↓reduceDIte]
        omega
      · have hne0 : ¬ (i.val = 0) := by omega
        have hlt2 : ¬ (i.val < q) := by omega
        simp [hq1, hlt, hne0, hlt2]

private lemma owMiss_le_kfMiss_sum {la lb lo : ℝ} (hla : 0 < la) (hlb : 0 < lb) (hlo : 0 < lo) (n : ℕ) :
    (∑ w ∈ owMissSet n, wordWeight la lb lo w) ≤ (∑ w ∈ kfMissSet n, wordWeight la lb lo w) ∧
    (n = 4 → (∑ w ∈ owMissSet n, wordWeight la lb lo w) < (∑ w ∈ kfMissSet n, wordWeight la lb lo w)) := by
  -- Helper: first index of letter `c` in `w` when `∃ i, w i = c`.
  let hasBoth (w : Fin n → Fin 3) : Prop := (∃ i : Fin n, w i = 1) ∧ (∃ i : Fin n, w i = 2)
  let firstIdx (w : Fin n → Fin 3) (c : Fin 3) (h : ∃ i : Fin n, w i = c) : ℕ :=
    Nat.find (show ∃ k : ℕ, ∃ hk : k < n, w ⟨k, hk⟩ = c from
      let ⟨i, hi⟩ := h; ⟨i.val, i.isLt, hi⟩)
  have hfirst_lt : ∀ (w : Fin n → Fin 3) (c : Fin 3) (h : ∃ i : Fin n, w i = c), firstIdx w c h < n := fun w c h =>
    (Nat.find_spec (show ∃ k : ℕ, ∃ hk : k < n, w ⟨k, hk⟩ = c from
      let ⟨i, hi⟩ := h; ⟨i.val, i.isLt, hi⟩)).1
  have hfirst_eq : ∀ (w : Fin n → Fin 3) (c : Fin 3) (h : ∃ i : Fin n, w i = c),
      w ⟨firstIdx w c h, hfirst_lt w c h⟩ = c := fun w c h =>
    (Nat.find_spec (show ∃ k : ℕ, ∃ hk : k < n, w ⟨k, hk⟩ = c from
      let ⟨i, hi⟩ := h; ⟨i.val, i.isLt, hi⟩)).2
  have hfirst_min : ∀ (w : Fin n → Fin 3) (c : Fin 3) (h : ∃ i : Fin n, w i = c)
      (k : ℕ) (hk : k < n), k < firstIdx w c h → w ⟨k, hk⟩ ≠ c := by
    intro w c h k hk hlt heq
    exact Nat.find_min (show ∃ k : ℕ, ∃ hk : k < n, w ⟨k, hk⟩ = c from
      let ⟨i, hi⟩ := h; ⟨i.val, i.isLt, hi⟩) hlt ⟨hk, heq⟩
  let qIdx (w : Fin n → Fin 3) (hb : hasBoth w) : ℕ :=
    max (firstIdx w 1 hb.1) (firstIdx w 2 hb.2)
  have hq_bounds : ∀ w hb, 1 ≤ qIdx w hb ∧ qIdx w hb < n := by
    intro w hb
    have hlt1 := hfirst_lt w 1 hb.1
    have hlt2 := hfirst_lt w 2 hb.2
    have hne : firstIdx w 1 hb.1 ≠ firstIdx w 2 hb.2 := by
      intro heq
      have h1 := hfirst_eq w 1 hb.1
      have h2 := hfirst_eq w 2 hb.2
      have hfin : (⟨firstIdx w 1 hb.1, hlt1⟩ : Fin n) = ⟨firstIdx w 2 hb.2, hlt2⟩ := Fin.ext heq
      rw [hfin, h2] at h1; cases h1
    dsimp only [qIdx]
    omega
  -- Key property: if `isOWMiss w` and `hasBoth w`, then `w (q - 1) = 0`.
  have hq_pred_zero : ∀ w, isOWMiss w → ∀ hb : hasBoth w,
      w ⟨qIdx w hb - 1, by have := hq_bounds w hb; omega⟩ = 0 := by
    intro w how hb
    have hqb := hq_bounds w hb
    set p1 := firstIdx w 1 hb.1
    set p2 := firstIdx w 2 hb.2
    have h1 := hfirst_eq w 1 hb.1
    have h2 := hfirst_eq w 2 hb.2
    have hne : p1 ≠ p2 := by
      intro heq
      have hfin : (⟨p1, hfirst_lt w 1 hb.1⟩ : Fin n) = ⟨p2, hfirst_lt w 2 hb.2⟩ := Fin.ext heq
      rw [hfin, h2] at h1; cases h1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hq_eq : qIdx w hb = p2 := max_eq_right hlt.le
      have hnot2 : w ⟨qIdx w hb - 1, by omega⟩ ≠ 2 :=
        hfirst_min w 2 hb.2 (qIdx w hb - 1) (by omega) (by omega)
      have hnot1 : w ⟨qIdx w hb - 1, by omega⟩ ≠ 1 := by
        intro hw1
        have hbad := how ⟨qIdx w hb - 1, by omega⟩ (by omega : qIdx w hb - 1 + 1 < n)
        have hnext : (⟨qIdx w hb - 1 + 1, by omega⟩ : Fin n) = ⟨p2, hfirst_lt w 2 hb.2⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hnext, h2] at hbad
        exact hbad (Or.inl ⟨hw1, rfl⟩)
      generalize hval : w ⟨qIdx w hb - 1, by omega⟩ = c at hnot1 hnot2 ⊢
      fin_cases c <;> simp_all
    · have hq_eq : qIdx w hb = p1 := max_eq_left hgt.le
      have hnot1 : w ⟨qIdx w hb - 1, by omega⟩ ≠ 1 :=
        hfirst_min w 1 hb.1 (qIdx w hb - 1) (by omega) (by omega)
      have hnot2 : w ⟨qIdx w hb - 1, by omega⟩ ≠ 2 := by
        intro hw2
        have hbad := how ⟨qIdx w hb - 1, by omega⟩ (by omega : qIdx w hb - 1 + 1 < n)
        have hnext : (⟨qIdx w hb - 1 + 1, by omega⟩ : Fin n) = ⟨p1, hfirst_lt w 1 hb.1⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hnext, h1] at hbad
        exact hbad (Or.inr ⟨hw2, rfl⟩)
      generalize hval : w ⟨qIdx w hb - 1, by omega⟩ = c at hnot1 hnot2 ⊢
      fin_cases c <;> simp_all
  -- Define the weight-preserving map `owToKF : (Fin n → Fin 3) → (Fin n → Fin 3)`.
  let owToKF (w : Fin n → Fin 3) : Fin n → Fin 3 :=
    if hb : hasBoth w then
      w ∘ rotIdx (qIdx w hb) (hq_bounds w hb).1 (hq_bounds w hb).2
    else w
  have howToKF_weight : ∀ w : Fin n → Fin 3,
      wordWeight la lb lo (owToKF w) = wordWeight la lb lo w := by
    intro w
    dsimp only [owToKF]
    split_ifs with hb
    · unfold wordWeight
      exact Equiv.prod_comp (rotIdx (qIdx w hb) (hq_bounds w hb).1 (hq_bounds w hb).2)
        (fun i => letRate la lb lo (w i))
    · rfl
  have howToKF_mem : ∀ w ∈ owMissSet n, owToKF w ∈ kfMissSet n := by
    intro w hw
    have how : isOWMiss w := (Finset.mem_filter.mp hw).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [owToKF]
    split_ifs with hb
    · right; right
      have hqb := hq_bounds w hb
      refine ⟨by omega, ?_⟩
      change w (rotIdx (qIdx w hb) hqb.1 hqb.2 ⟨0, by omega⟩) = 0
      simp only [rotIdx, Equiv.coe_fn_mk, ↓reduceDIte]
      exact hq_pred_zero w how hb
    · by_cases h1 : ∃ i : Fin n, w i = 1
      · right; left; intro i hi; exact hb ⟨h1, ⟨i, hi⟩⟩
      · left; intro i hi; exact h1 ⟨i, hi⟩
  -- Key invariance: for `w ∈ owMissSet n` with `hasBoth w`, `owToKF w` also has `hasBoth` AND the SAME `qIdx`!
  have howToKF_hasBoth : ∀ w (hb : hasBoth w), hasBoth (owToKF w) := by
    intro w hb
    dsimp only [owToKF]
    simp only [hb, ↓reduceDIte]
    let σ := rotIdx (qIdx w hb) (hq_bounds w hb).1 (hq_bounds w hb).2
    constructor
    · obtain ⟨i, hi⟩ := hb.1
      exact ⟨σ.symm i, by simp [σ, hi]⟩
    · obtain ⟨i, hi⟩ := hb.2
      exact ⟨σ.symm i, by simp [σ, hi]⟩
  have howToKF_q_eq : ∀ w (how : isOWMiss w) (hb : hasBoth w),
      qIdx (owToKF w) (howToKF_hasBoth w hb) = qIdx w hb := by
    intro w how hb
    set q := qIdx w hb
    have hqb : 1 ≤ q ∧ q < n := hq_bounds w hb
    have hwq0 : w ⟨q - 1, by omega⟩ = 0 := hq_pred_zero w how hb
    have hw'_eval : ∀ j : Fin n,
        owToKF w j =
          if h0 : j.val = 0 then 0
          else if hlt : j.val < q then w ⟨j.val - 1, by omega⟩
          else w j := by
      intro j
      dsimp only [owToKF]
      simp only [hb, ↓reduceDIte]
      change w (rotIdx q hqb.1 hqb.2 j) = _
      by_cases h0 : j.val = 0
      · simp only [rotIdx, Equiv.coe_fn_mk, h0, ↓reduceDIte]; exact hwq0
      · by_cases hlt : j.val < q
        · simp only [rotIdx, Equiv.coe_fn_mk, h0, hlt, ↓reduceDIte]
        · simp only [rotIdx, Equiv.coe_fn_mk, h0, hlt, ↓reduceDIte]
    -- Show `firstIdx (owToKF w) c = if firstIdx w c < q then firstIdx w c + 1 else q` when `firstIdx w c ≤ q`.
    have hfirst_shift : ∀ (c : Fin 3) (hc0 : c ≠ 0) (hc : ∃ i : Fin n, w i = c)
        (hp_le : firstIdx w c hc ≤ q) (hc' : ∃ i : Fin n, owToKF w i = c),
        firstIdx (owToKF w) c hc' =
          if firstIdx w c hc < q then firstIdx w c hc + 1 else q := by
      intro c hc0 hc hp_le hc'
      set p := firstIdx w c hc
      have hp_eq : w ⟨p, hfirst_lt w c hc⟩ = c := hfirst_eq w c hc
      dsimp only [firstIdx]
      rw [Nat.find_eq_iff]
      by_cases hlt : p < q
      · simp only [hlt, ↓reduceIte]
        have hp_ne : p ≠ q - 1 := by
          intro heq
          have hfin : (⟨p, hfirst_lt w c hc⟩ : Fin n) = ⟨q - 1, by omega⟩ := Fin.ext heq
          rw [hfin, hwq0] at hp_eq
          exact hc0 hp_eq.symm
        have hp1_lt : p + 1 < q := by omega
        refine ⟨⟨by omega, ?_⟩, fun k hk ⟨hkn, hwk⟩ => ?_⟩
        · rw [hw'_eval ⟨p + 1, by omega⟩]
          have hne0 : ¬ (p + 1 = 0) := by omega
          simp only [hne0, hp1_lt, ↓reduceDIte]
          have hfin : (⟨p + 1 - 1, by omega⟩ : Fin n) = ⟨p, hfirst_lt w c hc⟩ :=
            Fin.ext (show p + 1 - 1 = p by omega)
          rw [hfin, hp_eq]
        · rw [hw'_eval ⟨k, hkn⟩] at hwk
          by_cases hk0 : k = 0
          · simp only [hk0, ↓reduceDIte] at hwk; exact hc0 hwk.symm
          · have hkq : k < q := by omega
            simp only [hk0, hkq, ↓reduceDIte] at hwk
            exact hfirst_min w c hc (k - 1) (by omega) (by omega) hwk
      · simp only [hlt, ↓reduceIte]
        have hp_eq_q : p = q := by omega
        refine ⟨⟨hqb.2, ?_⟩, fun k hk ⟨hkn, hwk⟩ => ?_⟩
        · rw [hw'_eval ⟨q, hqb.2⟩]
          have hne0 : ¬ (q = 0) := by omega
          have hnotlt : ¬ (q < q) := Nat.lt_irrefl q
          simp only [hne0, hnotlt, ↓reduceDIte]
          have hfin : (⟨q, hqb.2⟩ : Fin n) = ⟨p, hfirst_lt w c hc⟩ := Fin.ext hp_eq_q.symm
          rw [hfin, hp_eq]
        · rw [hw'_eval ⟨k, hkn⟩] at hwk
          by_cases hk0 : k = 0
          · simp only [hk0, ↓reduceDIte] at hwk; exact hc0 hwk.symm
          · simp only [hk0, hk, ↓reduceDIte] at hwk
            exact hfirst_min w c hc (k - 1) (by omega) (by omega) hwk
    have h1 := hfirst_shift 1 (by decide) hb.1 (le_max_left _ _) (howToKF_hasBoth w hb).1
    have h2 := hfirst_shift 2 (by decide) hb.2 (le_max_right _ _) (howToKF_hasBoth w hb).2
    dsimp only [qIdx]
    rw [h1, h2]
    have hmax : max (firstIdx w 1 hb.1) (firstIdx w 2 hb.2) = q := rfl
    split_ifs <;> omega
  -- Injectivity of `owToKF` on `owMissSet n`
  have howToKF_inj : Set.InjOn owToKF (owMissSet n : Set (Fin n → Fin 3)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have how₁ : isOWMiss w₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hw₁)).2
    have how₂ : isOWMiss w₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hw₂)).2
    have hb_iff : hasBoth w₁ ↔ hasBoth w₂ := by
      have hiff : ∀ w, hasBoth (owToKF w) ↔ hasBoth w := fun w => by
        constructor
        · intro hb'; by_contra hb
          dsimp only [owToKF] at hb'; simp only [hb, ↓reduceDIte] at hb'
        · exact howToKF_hasBoth w
      rw [← hiff w₁, heq, hiff w₂]
    by_cases hb₁ : hasBoth w₁
    · have hb₂ : hasBoth w₂ := hb_iff.mp hb₁
      have hq_eq : qIdx w₁ hb₁ = qIdx w₂ hb₂ := by
        have h1 := howToKF_q_eq w₁ how₁ hb₁
        have h2 := howToKF_q_eq w₂ how₂ hb₂
        have h3 : qIdx (owToKF w₁) (howToKF_hasBoth w₁ hb₁) = qIdx (owToKF w₂) (howToKF_hasBoth w₂ hb₂) := by
          simp only [qIdx, firstIdx, heq]
        omega
      dsimp only [owToKF] at heq
      simp only [hb₁, hb₂, ↓reduceDIte] at heq
      have hrot_eq : rotIdx (qIdx w₁ hb₁) (hq_bounds w₁ hb₁).1 (hq_bounds w₁ hb₁).2 =
          rotIdx (qIdx w₂ hb₂) (hq_bounds w₂ hb₂).1 (hq_bounds w₂ hb₂).2 := by
        ext j; simp only [rotIdx, Equiv.coe_fn_mk, hq_eq]
      rw [← hrot_eq] at heq
      funext i
      have := congrFun heq ((rotIdx (qIdx w₁ hb₁) (hq_bounds w₁ hb₁).1 (hq_bounds w₁ hb₁).2).symm i)
      simpa using this
    · have hb₂ : ¬ hasBoth w₂ := fun h => hb₁ (hb_iff.mpr h)
      dsimp only [owToKF] at heq
      simpa only [hb₁, hb₂, ↓reduceDIte] using heq
  -- Weight inequality via image injection
  have himg_sub : (owMissSet n).image owToKF ⊆ kfMissSet n := by
    intro w' hw'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hw'
    exact howToKF_mem w hw
  have hsum_img : ∑ w ∈ owMissSet n, wordWeight la lb lo w =
      ∑ w' ∈ (owMissSet n).image owToKF, wordWeight la lb lo w' := by
    rw [Finset.sum_image (fun a ha b hb h => howToKF_inj ha hb h)]
    exact Finset.sum_congr rfl fun w _ => (howToKF_weight w).symm
  constructor
  · rw [hsum_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub
      (fun w _ _ => (wordWeight_pos hla hlb hlo w).le)
  · intro hn4
    subst hn4
    let wstar : Fin 4 → Fin 3 := ![0, 1, 2, 1]
    have hwstar_mem : wstar ∈ kfMissSet 4 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr ⟨by omega, rfl⟩)⟩
    have hwstar_not_img : wstar ∉ (owMissSet 4).image owToKF := by
      intro hmem
      obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hmem
      have how : isOWMiss w := (Finset.mem_filter.mp hw).2
      have hb_star : hasBoth wstar := ⟨⟨1, rfl⟩, ⟨2, rfl⟩⟩
      have hb_w : hasBoth w := by
        by_contra hnb
        dsimp only [owToKF] at heq; simp only [hnb, ↓reduceDIte] at heq
        exact hnb (heq.symm ▸ hb_star)
      have hq_star : qIdx wstar hb_star = 2 := by
        have h1 : firstIdx wstar 1 hb_star.1 = 1 := by
          dsimp only [firstIdx]; rw [Nat.find_eq_iff]
          refine ⟨⟨by omega, rfl⟩, fun k hk ⟨_, hwk⟩ => ?_⟩
          have hk0 : k = 0 := by omega
          subst hk0; cases hwk
        have h2 : firstIdx wstar 2 hb_star.2 = 2 := by
          dsimp only [firstIdx]; rw [Nat.find_eq_iff]
          refine ⟨⟨by omega, rfl⟩, fun k hk ⟨_, hwk⟩ => ?_⟩
          interval_cases k <;> cases hwk
        dsimp only [qIdx]; rw [h1, h2]; rfl
      have hq_w : qIdx w hb_w = 2 := by
        have h1 := howToKF_q_eq w how hb_w
        have h2 : qIdx (owToKF w) (howToKF_hasBoth w hb_w) = qIdx wstar hb_star := by
          simp only [qIdx, firstIdx, heq]
        omega
      have hw2 : w ⟨2, by omega⟩ = 2 := by
        have h := congrFun heq (2 : Fin 4)
        dsimp only [owToKF] at h
        simp only [hb_w, ↓reduceDIte, Function.comp_apply] at h
        have hrot2 : rotIdx (qIdx w hb_w) (hq_bounds w hb_w).1 (hq_bounds w hb_w).2 (2 : Fin 4) = (2 : Fin 4) := by
          simp [rotIdx, hq_w]
        rw [hrot2] at h
        exact h
      have hw3 : w ⟨3, by omega⟩ = 1 := by
        have h := congrFun heq (3 : Fin 4)
        dsimp only [owToKF] at h
        simp only [hb_w, ↓reduceDIte, Function.comp_apply] at h
        have hrot3 : rotIdx (qIdx w hb_w) (hq_bounds w hb_w).1 (hq_bounds w hb_w).2 (3 : Fin 4) = (3 : Fin 4) := by
          simp [rotIdx, hq_w]
        rw [hrot3] at h
        exact h
      exact how ⟨2, by omega⟩ (by omega : 2 + 1 < 4) (Or.inr ⟨hw2, hw3⟩)
    rw [hsum_img]
    have hsub_erase : (owMissSet 4).image owToKF ⊆ (kfMissSet 4).erase wstar :=
      Finset.subset_erase.mpr ⟨himg_sub, hwstar_not_img⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub_erase
      (fun w _ _ => (wordWeight_pos hla hlb hlo w).le)
    have hadd := Finset.add_sum_erase (kfMissSet 4) (wordWeight la lb lo) hwstar_mem
    linarith [wordWeight_pos hla hlb hlo wstar]

lemma pHitKF_lt_pHitOW {β la lb lo : ℝ} (hβ : 0 < β) (hla : 0 < la) (hlb : 0 < lb) (hlo : 0 < lo) :
    pHitKF β la lb lo < pHitOW β la lb lo := by
  let Λ := la + lb + lo
  have hΛ : 0 < Λ := by dsimp only [Λ]; linarith
  have hlalo : 0 < la + lo := by linarith
  have hlblo : 0 < lb + lo := by linarith
  let P : Matrix (Fin 3) (Fin 3) ℝ := ![![lo, lo, lo], ![la, la, 0], ![lb, 0, lb]]
  let R : ℕ → ℝ := fun n => ∑ w ∈ owMissSet n, wordWeight la lb lo w
  let Q : ℕ → ℝ := fun n => ∑ w ∈ kfMissSet n, wordWeight la lb lo w
  -- Step 1: Express `1 - pHitOW = exp (-Λ * β) * ∑' n, (β^n / n!) * R n`.
  have hdecomp : β • owCTMC la lb lo = (-β * Λ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + β • P := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul];
       simp [owCTMC, P, Λ]; try ring)
  have hcomm : Commute ((-β * Λ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (β • P) := by
    simp [Commute, SemiconjBy, smul_smul, mul_comm]
  have hOW_series : HasSum (fun n : ℕ => (β ^ n / (n.factorial : ℝ)) * R n)
      (∑ i : Fin 3, (NormedSpace.exp (β • P)) i 0) := by
    have hmat := matrix_exp_hasSum (β • P)
    let L : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
      { toLinearMap :=
          { toFun := fun A => ∑ i : Fin 3, A i 0
            map_add' := fun A B => by simp [Finset.sum_add_distrib]
            map_smul' := fun c A => by simp [Finset.mul_sum] }
        cont := continuous_finsetSum Finset.univ fun i _ =>
          (continuous_apply 0).comp (continuous_apply i) }
    have hL := hmat.map L L.continuous
    refine hL.congr_fun fun n => ?_
    symm
    change ∑ i : Fin 3, (((n.factorial : ℝ)⁻¹ : ℝ) • (β • P) ^ n) i 0 =
      (β ^ n / (n.factorial : ℝ)) * R n
    have hstep : ∀ i : Fin 3,
        ((((n.factorial : ℝ)⁻¹ : ℝ) • (β • P) ^ n) : Matrix (Fin 3) (Fin 3) ℝ) i 0 =
        ((n.factorial : ℝ)⁻¹ * β ^ n) * (P ^ n) i 0 := by
      intro i
      rw [smul_pow, smul_smul]; rfl
    simp_rw [hstep, ← Finset.mul_sum]
    have hsum_col : ∑ i : Fin 3, (P ^ n) i 0 = R n := by
      have h1 : ∑ i : Fin 3, (P ^ n) i 0 = ∑ i : Fin 3, ∑ w ∈ owEndSet n i, wordWeight la lb lo w :=
        Finset.sum_congr rfl fun i _ => owStepMatrix_pow_col0 n i
      exact h1.trans (sum_owEndSet_eq_owMissSet la lb lo n)
    rw [hsum_col]; ring
  have h1mOW : 1 - pHitOW β la lb lo =
      Real.exp (-Λ * β) * ∑' n : ℕ, (β ^ n / (n.factorial : ℝ)) * R n := by
    unfold pHitOW
    rw [sub_sub_cancel, hdecomp, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one_fin3,
      Matrix.smul_mul, Matrix.one_mul]
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [← hOW_series.tsum_eq]
    congr 2; ring
  -- Step 2: Express `1 - pHitKF = exp (-Λ * β) * ∑' n, (β^n / n!) * Q n`.
  have hQ_hasSum : HasSum (fun n : ℕ => (β ^ n / (n.factorial : ℝ)) * Q n)
      (1 + (lo / Λ) * (Real.exp (Λ * β) - 1) +
        (la / (la + lo)) * (Real.exp ((la + lo) * β) - 1) +
        (lb / (lb + lo)) * (Real.exp ((lb + lo) * β) - 1)) := by
    have hexp_tail : ∀ c r : ℝ, r ≠ 0 →
        HasSum (fun m : ℕ => (β ^ (m + 1) / ((m + 1).factorial : ℝ)) * (c * r ^ m))
          ((c / r) * (Real.exp (r * β) - 1)) := by
      intro c r hr
      have h0 : HasSum (fun n : ℕ => (r * β) ^ n / (n.factorial : ℝ)) (Real.exp (r * β)) := by
        rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (r * β)
      rw [← hasSum_nat_add_iff' 1] at h0
      simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h0
      have h1 := h0.mul_left (c / r)
      refine h1.congr_fun fun m => ?_
      rw [mul_pow, pow_succ r m]
      have hfac : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp [hr, hfac]
    have htail := ((hexp_tail lo Λ hΛ.ne').add (hexp_tail la (la + lo) hlalo.ne')).add
      (hexp_tail lb (lb + lo) hlblo.ne')
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    have hQ0 : Q 0 = 1 := sum_kfMissSet_eq la lb lo 0
    rw [hQ0]
    have hrhs : 1 + lo / Λ * (Real.exp (Λ * β) - 1) +
        la / (la + lo) * (Real.exp ((la + lo) * β) - 1) +
        lb / (lb + lo) * (Real.exp ((lb + lo) * β) - 1) - 1 =
      lo / Λ * (Real.exp (Λ * β) - 1) +
        la / (la + lo) * (Real.exp ((la + lo) * β) - 1) +
        lb / (lb + lo) * (Real.exp ((lb + lo) * β) - 1) := by ring
    rw [hrhs]
    refine htail.congr_fun fun m => ?_
    dsimp only [Q]
    rw [sum_kfMissSet_eq la lb lo (m + 1)]
    dsimp only [Λ]; ring
  have h1mKF : 1 - pHitKF β la lb lo =
      Real.exp (-Λ * β) * ∑' n : ℕ, (β ^ n / (n.factorial : ℝ)) * Q n := by
    rw [pHitKF_closed_form hβ hla hlb hlo, hQ_hasSum.tsum_eq]
    have he1 : Real.exp (-Λ * β) * Real.exp (Λ * β) = 1 := by
      rw [← Real.exp_add, show -Λ * β + Λ * β = 0 by ring, Real.exp_zero]
    have he2 : Real.exp (-Λ * β) * Real.exp ((la + lo) * β) = Real.exp (-lb * β) := by
      rw [← Real.exp_add]; congr 1; dsimp only [Λ]; ring
    have he3 : Real.exp (-Λ * β) * Real.exp ((lb + lo) * β) = Real.exp (-la * β) := by
      rw [← Real.exp_add]; congr 1; dsimp only [Λ]; ring
    have hmul_expand :
        Real.exp (-Λ * β) * (1 + lo / Λ * (Real.exp (Λ * β) - 1) +
          la / (la + lo) * (Real.exp ((la + lo) * β) - 1) +
          lb / (lb + lo) * (Real.exp ((lb + lo) * β) - 1)) =
        Real.exp (-Λ * β) + lo / Λ * (1 - Real.exp (-Λ * β)) +
          la / (la + lo) * (Real.exp (-lb * β) - Real.exp (-Λ * β)) +
          lb / (lb + lo) * (Real.exp (-la * β) - Real.exp (-Λ * β)) := by
      calc Real.exp (-Λ * β) * (1 + lo / Λ * (Real.exp (Λ * β) - 1) +
              la / (la + lo) * (Real.exp ((la + lo) * β) - 1) +
              lb / (lb + lo) * (Real.exp ((lb + lo) * β) - 1))
          = Real.exp (-Λ * β) +
              lo / Λ * (Real.exp (-Λ * β) * Real.exp (Λ * β) - Real.exp (-Λ * β)) +
              la / (la + lo) * (Real.exp (-Λ * β) * Real.exp ((la + lo) * β) - Real.exp (-Λ * β)) +
              lb / (lb + lo) * (Real.exp (-Λ * β) * Real.exp ((lb + lo) * β) - Real.exp (-Λ * β)) := by ring
        _ = _ := by rw [he1, he2, he3]
    rw [hmul_expand]
    field_simp [hΛ.ne', hlalo.ne', hlblo.ne']
    dsimp only [Λ]; ring
  -- Step 3: Strict termwise comparison at `n = 4`!
  have hlt_tsum : (∑' n : ℕ, (β ^ n / (n.factorial : ℝ)) * R n) <
      (∑' n : ℕ, (β ^ n / (n.factorial : ℝ)) * Q n) := by
    refine hOW_series.summable.tsum_lt_tsum (i := 4) (fun n => ?_) ?_ hQ_hasSum.summable
    · exact mul_le_mul_of_nonneg_left (owMiss_le_kfMiss_sum hla hlb hlo n).1 (by positivity)
    · exact mul_lt_mul_of_pos_left ((owMiss_le_kfMiss_sum hla hlb hlo 4).2 rfl) (by positivity)
  have hlt_1m : 1 - pHitOW β la lb lo < 1 - pHitKF β la lb lo := by
    rw [h1mOW, h1mKF]
    exact mul_lt_mul_of_pos_left hlt_tsum (Real.exp_pos _)
  linarith

/-! ### Part 4: `totColKernel` integral representation, strict convexity & strict Jensen -/

lemma totColKernel_eq_integral {β x : ℝ} (_hβ : 0 < β) (hx : 0 < x) :
    totColKernel β x = ∫ s in (0 : ℝ)..β, (β - s) * Real.exp (-x * s) := by
  unfold totColKernel
  let F : ℝ → ℝ := fun s => (-(β - s) / x + 1 / x ^ 2) * Real.exp (-x * s)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) β, HasDerivAt F ((β - s) * Real.exp (-x * s)) s := by
    intro s _
    have hd1 : HasDerivAt (fun t : ℝ => -(β - t) / x + 1 / x ^ 2) (1 / x) s := by
      have h := (((hasDerivAt_const s β).sub (hasDerivAt_id' s)).neg.div_const x).add
        (hasDerivAt_const s (1 / x ^ 2))
      exact h.congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t : ℝ => -x * t) (-x) s :=
      ((hasDerivAt_id' s).const_mul (-x)).congr_deriv (by ring)
    have hF := hd1.mul hd2.exp
    refine hF.congr_deriv ?_
    field_simp [hx.ne']; ring
  have hint : IntervalIntegrable (fun s : ℝ => (β - s) * Real.exp (-x * s)) volume (0 : ℝ) β :=
    ((continuous_const.sub continuous_id).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [sub_self, neg_zero, zero_div, zero_add, mul_zero, Real.exp_zero, sub_zero]
  field_simp [hx.ne']; ring

lemma totColKernel_nonneg_and_le {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    0 ≤ totColKernel β x ∧ totColKernel β x ≤ β ^ 2 / 2 := by
  rw [totColKernel_eq_integral hβ hx]
  have hint1 : IntervalIntegrable (fun s : ℝ => (β - s) * Real.exp (-x * s)) volume (0 : ℝ) β :=
    ((continuous_const.sub continuous_id).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun s : ℝ => β - s) volume (0 : ℝ) β :=
    (continuous_const.sub continuous_id).intervalIntegrable _ _
  constructor
  · exact intervalIntegral.integral_nonneg hβ.le fun s hs =>
      mul_nonneg (by linarith [hs.2]) (Real.exp_pos _).le
  · have hle : ∫ s in (0 : ℝ)..β, (β - s) * Real.exp (-x * s) ≤ ∫ s in (0 : ℝ)..β, (β - s) := by
      refine intervalIntegral.integral_mono_on hβ.le hint1 hint2 fun s hs => ?_
      have hexp : Real.exp (-x * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      nlinarith [hs.2]
    have hval : ∫ s in (0 : ℝ)..β, (β - s) = β ^ 2 / 2 := by
      let F : ℝ → ℝ := fun s => β * s - s ^ 2 / 2
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) β, HasDerivAt F (β - s) s := by
        intro s _
        have h := ((hasDerivAt_id' s).const_mul β).sub ((hasDerivAt_pow 2 s).div_const 2)
        exact h.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint2]
      dsimp only [F]; ring
    linarith

lemma totColKernel_strictConvex_and_jensen {β u c₁ : ℝ} (hβ : 0 < β) (hu : 0 ≤ u) (hc₁ : 0 < c₁) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun r => totColKernel β (r + u)) ∧
    totColKernel β (1 + u) < ∫ r in Set.Ioi (0 : ℝ), totColKernel β (r + u) * igDensity c₁ r := by
  constructor
  · -- Strict convexity on `Ioi 0`
    refine ⟨convex_Ioi 0, fun r₁ hr₁ r₂ hr₂ hne a b ha hb hab => ?_⟩
    have hr₁' : 0 < r₁ := mem_Ioi.mp hr₁
    have hr₂' : 0 < r₂ := mem_Ioi.mp hr₂
    have hrm_pos : 0 < a * r₁ + b * r₂ + u := by nlinarith
    have hr₁u : 0 < r₁ + u := by linarith
    have hr₂u : 0 < r₂ + u := by linarith
    simp only [smul_eq_mul]
    rw [totColKernel_eq_integral hβ hrm_pos, totColKernel_eq_integral hβ hr₁u,
      totColKernel_eq_integral hβ hr₂u]
    have hint : ∀ y : ℝ, IntervalIntegrable (fun s : ℝ => (β - s) * Real.exp (-y * s)) volume (0 : ℝ) β :=
      fun y => ((continuous_const.sub continuous_id).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    let diff : ℝ → ℝ := fun s =>
      (β - s) * (a * Real.exp (-(r₁ + u) * s) + b * Real.exp (-(r₂ + u) * s) -
        Real.exp (-(a * r₁ + b * r₂ + u) * s))
    have hdiff_int : ∫ s in (0 : ℝ)..β, diff s =
        a * (∫ s in (0 : ℝ)..β, (β - s) * Real.exp (-(r₁ + u) * s)) +
        b * (∫ s in (0 : ℝ)..β, (β - s) * Real.exp (-(r₂ + u) * s)) -
        (∫ s in (0 : ℝ)..β, (β - s) * Real.exp (-(a * r₁ + b * r₂ + u) * s)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((hint _).const_mul a) ((hint _).const_mul b),
        ← intervalIntegral.integral_sub (((hint _).const_mul a).add ((hint _).const_mul b)) (hint _)]
      refine intervalIntegral.integral_congr fun s _ => by dsimp only [diff]; ring
    have hdiff_pos : 0 < ∫ s in (0 : ℝ)..β, diff s := by
      have hcont : ContinuousOn diff (Set.Icc 0 β) := by
        refine ((continuous_const.sub continuous_id).mul ?_).continuousOn
        exact ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add
          (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).sub
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      have hnn : ∀ s ∈ Set.Icc (0 : ℝ) β, 0 ≤ diff s := by
        intro s hs
        dsimp only [diff]
        refine mul_nonneg (by linarith [hs.2]) ?_
        have hcvx := strictConvexOn_exp.convexOn.2 (Set.mem_univ (-(r₁ + u) * s))
          (Set.mem_univ (-(r₂ + u) * s)) ha.le hb.le hab
        simp only [smul_eq_mul] at hcvx
        have harg : a * (-(r₁ + u) * s) + b * (-(r₂ + u) * s) = -(a * r₁ + b * r₂ + u) * s := by
          linear_combination -(u * s) * hab
        rw [harg] at hcvx; linarith
      have hpos_mid : 0 < diff (β / 2) := by
        dsimp only [diff]
        refine mul_pos (by linarith) ?_
        have hne_s : -(r₁ + u) * (β / 2) ≠ -(r₂ + u) * (β / 2) := by
          intro h; apply hne
          have hβ2 : β / 2 ≠ 0 := by linarith
          have := mul_right_cancel₀ hβ2 h
          linarith
        have hcvx := strictConvexOn_exp.2 (Set.mem_univ (-(r₁ + u) * (β / 2)))
          (Set.mem_univ (-(r₂ + u) * (β / 2))) hne_s ha hb hab
        simp only [smul_eq_mul] at hcvx
        have harg : a * (-(r₁ + u) * (β / 2)) + b * (-(r₂ + u) * (β / 2)) =
            -(a * r₁ + b * r₂ + u) * (β / 2) := by
          linear_combination -(u * (β / 2)) * hab
        rw [harg] at hcvx; linarith
      exact intervalIntegral.integral_pos hβ hcont (fun s hs => hnn s ⟨hs.1.le, hs.2⟩)
        ⟨β / 2, ⟨by linarith, by linarith⟩, hpos_mid⟩
    linarith
  · -- Strict Jensen amplification via supporting tangent line at `r = 1`
    let m : ℝ := -(∫ s in (0 : ℝ)..β, s * (β - s) * Real.exp (-(1 + u) * s))
    have h1u : 0 < 1 + u := by linarith
    have htan : ∀ r : ℝ, 0 < r →
        totColKernel β (1 + u) + m * (r - 1) ≤ totColKernel β (r + u) ∧
        (r ≠ 1 → totColKernel β (1 + u) + m * (r - 1) < totColKernel β (r + u)) := by
      intro r hr
      have hru : 0 < r + u := by linarith
      rw [totColKernel_eq_integral hβ hru, totColKernel_eq_integral hβ h1u]
      let gap : ℝ → ℝ := fun s =>
        (β - s) * Real.exp (-(1 + u) * s) * (Real.exp (-(r - 1) * s) - (1 - (r - 1) * s))
      have hint_ru : IntervalIntegrable (fun s : ℝ => (β - s) * Real.exp (-(r + u) * s)) volume (0 : ℝ) β :=
        ((continuous_const.sub continuous_id).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      have hint_1u : IntervalIntegrable (fun s : ℝ => (β - s) * Real.exp (-(1 + u) * s)) volume (0 : ℝ) β :=
        ((continuous_const.sub continuous_id).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      have hint_m : IntervalIntegrable (fun s : ℝ => s * (β - s) * Real.exp (-(1 + u) * s)) volume (0 : ℝ) β :=
        ((continuous_id.mul (continuous_const.sub continuous_id)).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      have hgap_int : ∫ s in (0 : ℝ)..β, gap s =
          (∫ s in (0 : ℝ)..β, (β - s) * Real.exp (-(r + u) * s)) -
          ((∫ s in (0 : ℝ)..β, (β - s) * Real.exp (-(1 + u) * s)) + m * (r - 1)) := by
        dsimp only [m]
        have hrew : (∫ s in (0 : ℝ)..β, (β - s) * Real.exp (-(r + u) * s)) -
            ((∫ s in (0 : ℝ)..β, (β - s) * Real.exp (-(1 + u) * s)) +
              -(∫ s in (0 : ℝ)..β, s * (β - s) * Real.exp (-(1 + u) * s)) * (r - 1)) =
            ((∫ s in (0 : ℝ)..β, (β - s) * Real.exp (-(r + u) * s)) -
              (∫ s in (0 : ℝ)..β, (β - s) * Real.exp (-(1 + u) * s))) +
            (∫ s in (0 : ℝ)..β, s * (β - s) * Real.exp (-(1 + u) * s)) * (r - 1) := by ring
        rw [hrew, ← intervalIntegral.integral_mul_const (r - 1),
          ← intervalIntegral.integral_sub hint_ru hint_1u,
          ← intervalIntegral.integral_add (hint_ru.sub hint_1u) (hint_m.mul_const (r - 1))]
        refine intervalIntegral.integral_congr fun s _ => ?_
        dsimp only [gap]
        have hexp : Real.exp (-(1 + u) * s) * Real.exp (-(r - 1) * s) = Real.exp (-(r + u) * s) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (β - s) * Real.exp (-(1 + u) * s) * (Real.exp (-(r - 1) * s) - (1 - (r - 1) * s))
            = (β - s) * (Real.exp (-(1 + u) * s) * Real.exp (-(r - 1) * s)) -
                (β - s) * Real.exp (-(1 + u) * s) + s * (β - s) * Real.exp (-(1 + u) * s) * (r - 1) := by ring
          _ = _ := by rw [hexp]
      have hgap_nn : ∀ s ∈ Set.Icc (0 : ℝ) β, 0 ≤ gap s := by
        intro s hs
        dsimp only [gap]
        have h1 : 1 - (r - 1) * s ≤ Real.exp (-(r - 1) * s) := by
          linarith [Real.add_one_le_exp (-(r - 1) * s)]
        exact mul_nonneg (mul_nonneg (by linarith [hs.2]) (Real.exp_pos _).le) (by linarith)
      constructor
      · have hnn := intervalIntegral.integral_nonneg (μ := volume) hβ.le hgap_nn
        linarith
      · intro hr1
        have hcont : ContinuousOn gap (Set.Icc 0 β) := by
          refine (((continuous_const.sub continuous_id).mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul ?_).continuousOn
          exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
            (continuous_const.sub (continuous_const.mul continuous_id))
        have hpos_mid : 0 < gap (β / 2) := by
          dsimp only [gap]
          have hne0 : -(r - 1) * (β / 2) ≠ 0 := by
            have h1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
            have h2 : β / 2 ≠ 0 := by linarith
            exact mul_ne_zero (neg_ne_zero.mpr h1) h2
          have hlt := Real.add_one_lt_exp hne0
          have h1 : 0 < Real.exp (-(r - 1) * (β / 2)) - (1 - (r - 1) * (β / 2)) := by linarith
          have h2 : 0 < β - β / 2 := by linarith
          positivity
        have hpos := intervalIntegral.integral_pos hβ hcont (fun s hs => hgap_nn s ⟨hs.1.le, hs.2⟩)
          ⟨β / 2, ⟨by linarith, by linarith⟩, hpos_mid⟩
        linarith
    -- Integrate the supporting tangent line inequality against `igDensity c₁`.
    have hint_ig : IntegrableOn (fun r : ℝ => igDensity c₁ r) (Set.Ioi 0) volume :=
      integrableOn_igDensity hc₁
    have hint_rig : IntegrableOn (fun r : ℝ => r * igDensity c₁ r) (Set.Ioi 0) volume :=
      integrableOn_mul_igDensity hc₁
    have hint_lhs : IntegrableOn (fun r : ℝ => totColKernel β (r + u) * igDensity c₁ r) (Set.Ioi 0) volume := by
      refine (hint_ig.const_mul (β ^ 2 / 2)).mono' ?_ ?_
      · have hcont : ContinuousOn (fun r : ℝ => totColKernel β (r + u) * igDensity c₁ r) (Set.Ioi 0) := by
          refine ContinuousOn.mul ?_ ?_
          · unfold totColKernel
            refine (continuousOn_const.div (continuousOn_id.add continuousOn_const)
              (fun r hr => by change r + u ≠ 0; linarith [mem_Ioi.mp hr])).mul ?_
            exact continuousOn_const.sub ((continuousOn_const.sub
              (Real.continuous_exp.comp_continuousOn ((continuousOn_id.add continuousOn_const).neg.mul continuousOn_const))).div
              (continuousOn_id.add continuousOn_const)
              (fun r hr => by change r + u ≠ 0; linarith [mem_Ioi.mp hr]))
          · unfold igDensity
            refine ContinuousOn.mul ?_ ?_
            · exact continuousOn_const.div
                (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul (continuous_pow 3).continuousOn))
                (fun r hr => by have := mem_Ioi.mp hr; positivity)
            · exact Real.continuous_exp.comp_continuousOn
                ((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)).div
                  (continuousOn_const.mul continuousOn_id) (fun r hr => by have := mem_Ioi.mp hr; positivity))
        exact hcont.aestronglyMeasurable measurableSet_Ioi
      · refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_
        have hr0 : 0 < r := mem_Ioi.mp hr
        have hru : 0 < r + u := by linarith
        have hbd := totColKernel_nonneg_and_le hβ hru
        have hig_nn : 0 ≤ igDensity c₁ r := by unfold igDensity; positivity
        rw [Real.norm_of_nonneg (mul_nonneg hbd.1 hig_nn)]
        exact mul_le_mul_of_nonneg_right hbd.2 hig_nn
    let lin : ℝ → ℝ := fun r => (totColKernel β (1 + u) + m * (r - 1)) * igDensity c₁ r
    have hint_lin : IntegrableOn lin (Set.Ioi 0) volume := by
      have hrew : lin = fun r => (totColKernel β (1 + u) - m) * igDensity c₁ r + m * (r * igDensity c₁ r) := by
        funext r; dsimp only [lin]; ring
      rw [hrew]
      exact (hint_ig.const_mul _).add (hint_rig.const_mul _)
    have hval_lin : ∫ r in Set.Ioi (0 : ℝ), lin r = totColKernel β (1 + u) := by
      have hrew : lin = fun r => (totColKernel β (1 + u) - m) * igDensity c₁ r + m * (r * igDensity c₁ r) := by
        funext r; dsimp only [lin]; ring
      rw [hrew, integral_add (hint_ig.const_mul _) (hint_rig.const_mul _),
        integral_const_mul, integral_const_mul, integral_igDensity_eq_one hc₁,
        (igDensity_laplace_mean_var hc₁).2.1]
      ring
    -- Show `0 < ∫ r in Ioi 0, (totColKernel β (r + u) * igDensity c₁ r - lin r)` by restricting to `Icc 2 3`!
    let Δ : ℝ → ℝ := fun r => totColKernel β (r + u) * igDensity c₁ r - lin r
    have hΔ_int : IntegrableOn Δ (Set.Ioi 0) volume := hint_lhs.sub hint_lin
    have hΔ_nn : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ Δ r := fun r hr => by
      dsimp only [Δ, lin]
      have hig_nn : 0 ≤ igDensity c₁ r := by have := mem_Ioi.mp hr; unfold igDensity; positivity
      have hle := (htan r (mem_Ioi.mp hr)).1
      nlinarith
    have hΔ_ge_23 : ∫ r in Set.Ioc (2 : ℝ) 3, Δ r ≤ ∫ r in Set.Ioi (0 : ℝ), Δ r :=
      setIntegral_mono_set hΔ_int
        (ae_restrict_of_forall_mem measurableSet_Ioi hΔ_nn)
        (Filter.Eventually.of_forall fun r hr => show 0 < r by linarith [hr.1])
    have hΔ_23_pos : 0 < ∫ r in Set.Ioc (2 : ℝ) 3, Δ r := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (2 : ℝ) ≤ 3)]
      have hcont : ContinuousOn Δ (Set.Icc 2 3) := by
        have hcont_tot : ContinuousOn (fun r : ℝ => totColKernel β (r + u)) (Set.Icc 2 3) := by
          unfold totColKernel
          refine (continuousOn_const.div (continuousOn_id.add continuousOn_const)
            (fun r hr => by change r + u ≠ 0; linarith [hr.1])).mul ?_
          exact continuousOn_const.sub ((continuousOn_const.sub
            (Real.continuous_exp.comp_continuousOn ((continuousOn_id.add continuousOn_const).neg.mul continuousOn_const))).div
            (continuousOn_id.add continuousOn_const)
            (fun r hr => by change r + u ≠ 0; linarith [hr.1]))
        have hcont_ig : ContinuousOn (fun r : ℝ => igDensity c₁ r) (Set.Icc 2 3) := by
          unfold igDensity
          refine ContinuousOn.mul ?_ ?_
          · exact continuousOn_const.div
              (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul (continuous_pow 3).continuousOn))
              (fun r hr => by
                have hr0 : 0 < r := by linarith [hr.1]
                positivity)
          · exact Real.continuous_exp.comp_continuousOn
              ((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)).div
                (continuousOn_const.mul continuousOn_id) (fun r hr => by
                  have hr0 : 0 < r := by linarith [hr.1]
                  positivity))
        exact (hcont_tot.mul hcont_ig).sub
          ((continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).mul hcont_ig)
      have hnn23 : ∀ r ∈ Set.Ioc (2 : ℝ) 3, 0 ≤ Δ r := fun r hr => hΔ_nn r (show 0 < r by linarith [hr.1])
      have hpos2 : 0 < Δ 2 := by
        dsimp only [Δ, lin]
        have hlt := (htan 2 (by norm_num)).2 (by norm_num)
        have hig_pos : 0 < igDensity c₁ 2 := by unfold igDensity; positivity
        nlinarith
      exact intervalIntegral.integral_pos (by norm_num) hcont hnn23 ⟨2, ⟨le_rfl, by norm_num⟩, hpos2⟩
    have hsub_eq : ∫ r in Set.Ioi (0 : ℝ), Δ r =
        (∫ r in Set.Ioi (0 : ℝ), totColKernel β (r + u) * igDensity c₁ r) - totColKernel β (1 + u) := by
      rw [integral_sub hint_lhs hint_lin, hval_lin]
    linarith

end
end VowParallelCollision
