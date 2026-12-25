/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import VowParallelCollision.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Parallel Hazard Model: Two-Regime & Cubic-Speedup Limits

Proves Theorem 4, conjuncts (3)–(6):
- Integral representation of `hazardLambda` and dimensionless scaling of `hazardWallTime`.
- Classical regime limit `dimlessWallTime ρ - √(π/2) / ρ → 1` as `ρ → 0⁺`.
- Cubic speedup limit `(ρ^2 / 6)^(1/3) * dimlessWallTime ρ → Γ(4/3)` as `ρ → +∞`.
- Finite threshold `dimlessWallTime ρ < 1` for all `ρ ≥ 4`.
-/

@[expose] public section

namespace VowParallelCollision

open scoped BigOperators Classical Topology
open Filter MeasureTheory Set
noncomputable section

/-- Dimensionless hazard exponent shape `h(u) = u^2 / 2 - u + 1 - e^{-u}`. -/
def hazardShape (u : ℝ) : ℝ := u ^ 2 / 2 - u + 1 - Real.exp (-u)

@[fun_prop]
private lemma continuous_hazardShape : Continuous hazardShape := by
  unfold hazardShape
  fun_prop

private lemma hasDerivAt_hazardShape (u : ℝ) :
    HasDerivAt hazardShape (u - 1 + Real.exp (-u)) u := by
  unfold hazardShape
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := by
    convert (hasDerivAt_pow 2 u).div_const 2 using 1; ring
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
    simpa using (hasDerivAt_neg u).exp
  have h3 : HasDerivAt (fun x : ℝ => x ^ 2 / 2 - x + 1 - Real.exp (-x))
      (u - 1 + 0 - (-Real.exp (-u))) u :=
    ((h1.sub (hasDerivAt_id u)).add (hasDerivAt_const u (1 : ℝ))).sub h2
  convert h3 using 1
  ring

private lemma hazardShape_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ hazardShape u := by
  have hmono : MonotoneOn hazardShape (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) ?_ ?_ ?_
    · exact (by fun_prop : Continuous hazardShape).continuousOn
    · intro x _; exact (hasDerivAt_hazardShape x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hasDerivAt_hazardShape x).deriv]
      linarith [Real.add_one_le_exp (-x)]
  have h0 : hazardShape 0 = 0 := by simp [hazardShape]
  rw [← h0]
  exact hmono le_rfl hu hu

private lemma hazardShape_le_cube {u : ℝ} (hu : 0 ≤ u) : hazardShape u ≤ u ^ 3 / 6 := by
  let g : ℝ → ℝ := fun x => x ^ 3 / 6 - hazardShape x
  have hdg : ∀ x : ℝ, HasDerivAt g (x ^ 2 / 2 - (x - 1 + Real.exp (-x))) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t ^ 3 / 6) (x ^ 2 / 2) x := by
      convert (hasDerivAt_pow 3 x).div_const 6 using 1; ring
    exact h1.sub (hasDerivAt_hazardShape x)
  have hmono : MonotoneOn g (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) ?_ ?_ ?_
    · exact (show Continuous (fun x : ℝ => x ^ 3 / 6 - hazardShape x) by fun_prop).continuousOn
    · intro x _; exact (hdg x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hdg x).deriv]
      have hnn := hazardShape_nonneg hx.le
      simp only [hazardShape] at hnn
      linarith
  have h0 : g 0 = 0 := by simp [g, hazardShape]
  have hge := hmono le_rfl hu hu
  rw [h0] at hge
  simp only [g] at hge
  linarith

private lemma hazardShape_ge_cube_sub_quartic {u : ℝ} (hu : 0 ≤ u) :
    u ^ 3 / 6 - u ^ 4 / 24 ≤ hazardShape u := by
  let g : ℝ → ℝ := fun x => hazardShape x - x ^ 3 / 6 + x ^ 4 / 24
  have hdg : ∀ x : ℝ, HasDerivAt g ((x - 1 + Real.exp (-x)) - x ^ 2 / 2 + x ^ 3 / 6) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t ^ 3 / 6) (x ^ 2 / 2) x := by
      convert (hasDerivAt_pow 3 x).div_const 6 using 1; ring
    have h2 : HasDerivAt (fun t : ℝ => t ^ 4 / 24) (x ^ 3 / 6) x := by
      convert (hasDerivAt_pow 4 x).div_const 24 using 1; ring
    exact ((hasDerivAt_hazardShape x).sub h1).add h2
  have hmono : MonotoneOn g (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) ?_ ?_ ?_
    · exact (show Continuous (fun x : ℝ => hazardShape x - x ^ 3 / 6 + x ^ 4 / 24) by fun_prop).continuousOn
    · intro x _; exact (hdg x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hdg x).deriv]
      have hle := hazardShape_le_cube hx.le
      simp only [hazardShape] at hle
      linarith
  have h0 : g 0 = 0 := by simp [g, hazardShape]
  have hge := hmono le_rfl hu hu
  rw [h0] at hge
  simp only [g] at hge
  linarith

private lemma hazardShape_ge_cube_div_eight {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u ^ 3 / 8 ≤ hazardShape u := by
  have h := hazardShape_ge_cube_sub_quartic hu0
  have hdiff : u ^ 3 / 6 - u ^ 4 / 24 - u ^ 3 / 8 = u ^ 3 * (1 - u) / 24 := by ring
  have hnn : 0 ≤ u ^ 3 * (1 - u) / 24 := by
    have : 0 ≤ u ^ 3 := pow_nonneg hu0 3
    nlinarith
  linarith

private lemma exp_neg_one_le : Real.exp (-1 : ℝ) ≤ 3 / 8 := by
  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 4
  have hval : ∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (i.factorial : ℝ) = 8 / 3 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hval] at hsum
  rw [Real.exp_neg]
  have hinv := inv_anti₀ (show (0 : ℝ) < 8 / 3 by norm_num) hsum
  linarith

private lemma hazardShape_ge_shifted_quad {u : ℝ} (hu : 1 ≤ u) :
    (u - 1) ^ 2 / 2 + 1 / 8 ≤ hazardShape u := by
  have hexp : Real.exp (-u) ≤ 3 / 8 :=
    le_trans (Real.exp_le_exp.mpr (by linarith)) exp_neg_one_le
  simp only [hazardShape]
  nlinarith

private lemma hazardShape_ge_sq_div_ten {u : ℝ} (hu : 1 ≤ u) :
    u ^ 2 / 10 ≤ hazardShape u := by
  have h := hazardShape_ge_shifted_quad hu
  have hsq : 0 ≤ (2 * u - 5 / 2) ^ 2 / 10 := by positivity
  linarith

private lemma integrableOn_exp_neg_sq_hazardShape {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun u : ℝ => Real.exp (-ρ ^ 2 * hazardShape u)) (Ioi (0 : ℝ)) := by
  have hb : 0 < ρ ^ 2 / 10 := by positivity
  refine Integrable.mono'
    ((integrable_exp_neg_mul_sq hb).const_mul (Real.exp (ρ ^ 2 / 10))).integrableOn ?_ ?_
  · exact (by fun_prop : Continuous fun u : ℝ => Real.exp (-ρ ^ 2 * hazardShape u)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    by_cases hu1 : u < 1
    · have h1 : Real.exp (-ρ ^ 2 * hazardShape u) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := hazardShape_nonneg hu0.le
        nlinarith [sq_nonneg ρ]
      calc Real.exp (-ρ ^ 2 * hazardShape u) ≤ 1 := h1
        _ = Real.exp (ρ ^ 2 / 10) * Real.exp (-(ρ ^ 2 / 10)) := by rw [← Real.exp_add]; simp
        _ ≤ Real.exp (ρ ^ 2 / 10) * Real.exp (-(ρ ^ 2 / 10) * u ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
            have hu_sq : u ^ 2 ≤ 1 := by nlinarith
            nlinarith [sq_nonneg ρ]
    · have hu1' : 1 ≤ u := not_lt.mp hu1
      have h10 := hazardShape_ge_sq_div_ten hu1'
      have h1le : 1 ≤ Real.exp (ρ ^ 2 / 10) := by linarith [Real.add_one_le_exp (ρ ^ 2 / 10)]
      calc Real.exp (-ρ ^ 2 * hazardShape u)
          ≤ Real.exp (-(ρ ^ 2 / 10) * u ^ 2) := by
            apply Real.exp_le_exp.mpr
            nlinarith [sq_nonneg ρ]
        _ = 1 * Real.exp (-(ρ ^ 2 / 10) * u ^ 2) := (one_mul _).symm
        _ ≤ Real.exp (ρ ^ 2 / 10) * Real.exp (-(ρ ^ 2 / 10) * u ^ 2) :=
            mul_le_mul_of_nonneg_right h1le (Real.exp_nonneg _)

/-! ### Conjunct 3: Hazard integral and dimensionless scaling -/

/-- **Theorem 4 (conjunct 3a).** Integral representation of `hazardLambda`. -/
theorem hazardLambda_integral_eq {m N θ : ℝ} (_hm : 0 < m) (hN : 0 < N) (hθ : 0 < θ)
    {t : ℝ} (_ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, (m ^ 2 * s / N) * (1 - Real.exp (-θ * (t - s)))) =
      hazardLambda m N θ t := by
  let F : ℝ → ℝ := fun s =>
    (m ^ 2 / N) * (s ^ 2 / 2 - (s / θ) * Real.exp (-θ * (t - s)) +
      (1 / θ ^ 2) * Real.exp (-θ * (t - s)))
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt F ((m ^ 2 * s / N) * (1 - Real.exp (-θ * (t - s)))) s := by
    intro s _
    have harg : HasDerivAt (fun x : ℝ => -θ * (t - x)) θ s := by
      have hsub : HasDerivAt (fun x : ℝ => t - x) (-1) s := (hasDerivAt_id s).const_sub t
      convert hsub.const_mul (-θ) using 1
      ring
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-θ * (t - x))) (Real.exp (-θ * (t - s)) * θ) s :=
      harg.exp
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) s s := by
      convert (hasDerivAt_pow 2 s).div_const 2 using 1; ring
    have hprod : HasDerivAt (fun x : ℝ => (x / θ) * Real.exp (-θ * (t - x)))
        ((1 / θ) * Real.exp (-θ * (t - s)) + (s / θ) * (Real.exp (-θ * (t - s)) * θ)) s :=
      ((hasDerivAt_id s).div_const θ).mul hexp
    have hconst : HasDerivAt (fun x : ℝ => (1 / θ ^ 2) * Real.exp (-θ * (t - x)))
        ((1 / θ ^ 2) * (Real.exp (-θ * (t - s)) * θ)) s :=
      hexp.const_mul (1 / θ ^ 2)
    have hall := ((hsq.sub hprod).add hconst).const_mul (m ^ 2 / N)
    convert hall using 1
    field_simp [hN.ne', hθ.ne']
    ring
  have hcont : Continuous (fun s : ℝ => (m ^ 2 * s / N) * (1 - Real.exp (-θ * (t - s)))) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp only [F, hazardLambda, sub_self, mul_zero, Real.exp_zero, mul_one, zero_div, sub_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub]
  field_simp [hN.ne', hθ.ne']
  ring

/-- **Theorem 4 (conjunct 3b).** Dimensionless scaling identity for `hazardWallTime`. -/
theorem hazardWallTime_eq_dimless {m N θ : ℝ} (_hm : 0 < m) (hN : 0 < N) (hθ : 0 < θ) :
    hazardWallTime m N θ = (1 / θ) * dimlessWallTime (m / (θ * Real.sqrt N)) := by
  unfold hazardWallTime dimlessWallTime
  let g : ℝ → ℝ := fun u => Real.exp (-(m / (θ * Real.sqrt N)) ^ 2 * (u ^ 2 / 2 - u + 1 - Real.exp (-u)))
  have hcomp := integral_comp_mul_left_Ioi g (0 : ℝ) hθ
  simp only [mul_zero, smul_eq_mul, one_div] at hcomp ⊢
  rw [← hcomp]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
  simp only [g, hazardLambda]
  congr 1
  have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN.le
  have hs0 : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  field_simp [hN.ne', hθ.ne', hs0]
  rw [hsq]
  ring

/-! ### Conjunct 4: Classical regime limit `ρ → 0⁺` -/

private lemma exp_sub_one_le_mul_exp {x : ℝ} : Real.exp x - 1 ≤ x * Real.exp x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg x)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  linarith

private lemma integral_v_mul_exp_neg_half_sq :
    ∫ v in Ioi (0 : ℝ), v * Real.exp (-(1 / 2) * v ^ 2) = 1 := by
  let F : ℝ → ℝ := fun v => -Real.exp (-(1 / 2) * v ^ 2)
  have hderiv : ∀ v ∈ Ici (0 : ℝ), HasDerivAt F (v * Real.exp (-(1 / 2) * v ^ 2)) v := by
    intro v _
    have hp : HasDerivAt (fun x : ℝ => -(1 / 2) * x ^ 2) (-v) v := by
      convert (hasDerivAt_pow 2 v).const_mul (-(1 / 2) : ℝ) using 1; ring
    convert hp.exp.neg using 1
    ring
  have hnn : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ v * Real.exp (-(1 / 2) * v ^ 2) := fun v hv =>
    mul_nonneg (mem_Ioi.mp hv).le (Real.exp_nonneg _)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hbot : Tendsto (fun v : ℝ => -(1 / 2) * v ^ 2) atTop atBot := by
      have hsq : Tendsto (fun v : ℝ => v ^ 2) atTop atTop :=
        (tendsto_pow_atTop (show 2 ≠ 0 by norm_num)).comp tendsto_id
      exact Tendsto.const_mul_atTop_of_neg (by norm_num) hsq
    simpa [F] using (Real.tendsto_exp_atBot.comp hbot).neg
  have hFTC := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim
  simp only [F, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero, sub_neg_eq_add, zero_add] at hFTC
  exact hFTC

private lemma integrableOn_v_mul_exp_neg_quarter_sq :
    IntegrableOn (fun v : ℝ => v * Real.exp (-(1 / 4) * v ^ 2)) (Ioi (0 : ℝ)) := by
  let F : ℝ → ℝ := fun v => -2 * Real.exp (-(1 / 4) * v ^ 2)
  have hderiv : ∀ v ∈ Ici (0 : ℝ), HasDerivAt F (v * Real.exp (-(1 / 4) * v ^ 2)) v := by
    intro v _
    have hp : HasDerivAt (fun x : ℝ => -(1 / 4) * x ^ 2) (-(1 / 2) * v) v := by
      convert (hasDerivAt_pow 2 v).const_mul (-(1 / 4) : ℝ) using 1; ring
    convert (hp.exp.const_mul (-2 : ℝ)) using 1
    ring
  have hnn : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ v * Real.exp (-(1 / 4) * v ^ 2) := fun v hv =>
    mul_nonneg (mem_Ioi.mp hv).le (Real.exp_nonneg _)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hbot : Tendsto (fun v : ℝ => -(1 / 4) * v ^ 2) atTop atBot := by
      have hsq : Tendsto (fun v : ℝ => v ^ 2) atTop atTop :=
        (tendsto_pow_atTop (show 2 ≠ 0 by norm_num)).comp tendsto_id
      exact Tendsto.const_mul_atTop_of_neg (by norm_num) hsq
    simpa [F] using (Real.tendsto_exp_atBot.comp hbot).const_mul (-2 : ℝ)
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim

/-- **Theorem 4 (conjunct 4).** Classical regime limit `dimlessWallTime ρ - √(π/2)/ρ → 1` as `ρ → 0⁺`. -/
theorem dimlessWallTime_classical_limit :
    Tendsto (fun ρ : ℝ => dimlessWallTime ρ - Real.sqrt (Real.pi / 2) / ρ)
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  let A : ℝ → ℝ → ℝ := fun ρ v => ρ * v - ρ ^ 2 * (1 - Real.exp (-v / ρ))
  let F : ℝ → ℝ → ℝ := fun ρ v => Real.exp (-(1 / 2) * v ^ 2) * ((Real.exp (A ρ v) - 1) / ρ)
  have hA_bounds : ∀ {ρ v : ℝ}, 0 < ρ → 0 < v → 0 ≤ A ρ v ∧ A ρ v ≤ ρ * v := by
    intro ρ v hρ hv
    have hexp_ge : 1 - v / ρ ≤ Real.exp (-v / ρ) := by
      have h1 := Real.add_one_le_exp (-v / ρ)
      have h2 : -v / ρ + 1 = 1 - v / ρ := by ring
      linarith
    have hexp_le : Real.exp (-v / ρ) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hρ.le
    constructor
    · simp only [A]
      have h1 : 1 - Real.exp (-v / ρ) ≤ v / ρ := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ρ)
      have h3 : ρ ^ 2 * (v / ρ) = ρ * v := by field_simp [hρ.ne']
      linarith
    · simp only [A]
      have : 0 ≤ ρ ^ 2 * (1 - Real.exp (-v / ρ)) := mul_nonneg (sq_nonneg ρ) (by linarith)
      linarith
  -- Step 1: Express `dimlessWallTime ρ - √(π/2)/ρ = ∫ v in Ioi 0, F ρ v` for `ρ > 0`.
  have hrep : ∀ ρ : ℝ, 0 < ρ →
      dimlessWallTime ρ - Real.sqrt (Real.pi / 2) / ρ = ∫ v in Ioi (0 : ℝ), F ρ v := by
    intro ρ hρ
    have hdim : dimlessWallTime ρ =
        ρ⁻¹ * ∫ v in Ioi (0 : ℝ), Real.exp (-(1 / 2) * v ^ 2 + A ρ v) := by
      unfold dimlessWallTime
      let g : ℝ → ℝ := fun v => Real.exp (-(1 / 2) * v ^ 2 + A ρ v)
      have hcomp := integral_comp_mul_left_Ioi g (0 : ℝ) hρ
      simp only [mul_zero, smul_eq_mul] at hcomp
      rw [← hcomp]
      refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
      simp only [g, A]
      congr 1
      have hdiv : -(ρ * u) / ρ = -u := by field_simp [hρ.ne']
      rw [hdiv]
      ring
    have hgauss : Real.sqrt (Real.pi / 2) / ρ =
        ρ⁻¹ * ∫ v in Ioi (0 : ℝ), Real.exp (-(1 / 2) * v ^ 2) := by
      rw [integral_gaussian_Ioi (1 / 2 : ℝ)]
      have hsq : (Real.sqrt (Real.pi / (1 / 2 : ℝ)) / 2) ^ 2 = (Real.sqrt (Real.pi / 2)) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        ring
      have hsqrt_eq : Real.sqrt (Real.pi / (1 / 2 : ℝ)) / 2 = Real.sqrt (Real.pi / 2) := by
        nlinarith [Real.sqrt_nonneg (Real.pi / (1 / 2 : ℝ)), Real.sqrt_nonneg (Real.pi / 2)]
      rw [hsqrt_eq]
      ring
    have hint1 : IntegrableOn (fun v : ℝ => Real.exp (-(1 / 2) * v ^ 2 + A ρ v)) (Ioi (0 : ℝ)) := by
      have hcomp_int := (integrableOn_exp_neg_sq_hazardShape hρ)
      -- Direct domination by `exp(ρ^2) * exp(-(1/4) * v^2)` since `A ρ v ≤ ρ * v`!
      refine Integrable.mono'
        ((integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by norm_num)).const_mul (Real.exp (ρ ^ 2))).integrableOn
        (by fun_prop : Continuous fun v => Real.exp (-(1 / 2) * v ^ 2 + A ρ v)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv0 : 0 < v := mem_Ioi.mp hv
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hA := (hA_bounds hρ hv0).2
      have hsq : 0 ≤ (v / 2 - ρ) ^ 2 := sq_nonneg _
      nlinarith
    have hint2 : IntegrableOn (fun v : ℝ => Real.exp (-(1 / 2) * v ^ 2)) (Ioi (0 : ℝ)) :=
      (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)).integrableOn
    rw [hdim, hgauss, ← mul_sub, ← integral_sub hint1 hint2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun v _ => ?_)
    simp only [F, Real.exp_add]
    field_simp [hρ.ne']
  -- Step 2: Apply DCT on `nhdsWithin 0 (Ioi 0)` with bound `exp 1 * (v * exp (-v^2 / 4))`.
  let bound : ℝ → ℝ := fun v => Real.exp 1 * (v * Real.exp (-(1 / 4) * v ^ 2))
  have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) :=
    integrableOn_v_mul_exp_neg_quarter_sq.const_mul (Real.exp 1)
  have hIoo_mem : Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
    Ioo_mem_nhdsGT zero_lt_one
  have hF_meas : ∀ᶠ ρ in nhdsWithin (0 : ℝ) (Ioi 0),
      AEStronglyMeasurable (F ρ) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [hIoo_mem] with ρ _
    exact (by fun_prop : Continuous (F ρ)).aestronglyMeasurable
  have hF_bound : ∀ᶠ ρ in nhdsWithin (0 : ℝ) (Ioi 0),
      ∀ᵐ v ∂(volume.restrict (Ioi (0 : ℝ))), ‖F ρ v‖ ≤ bound v := by
    filter_upwards [hIoo_mem] with ρ hρ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : 0 < v := mem_Ioi.mp hv
    obtain ⟨hA0, hA_le⟩ := hA_bounds hρ.1 hv0
    have hF0 : 0 ≤ F ρ v := by
      refine mul_nonneg (Real.exp_nonneg _) (div_nonneg ?_ hρ.1.le)
      linarith [Real.one_le_exp hA0]
    rw [Real.norm_of_nonneg hF0]
    have hratio : (Real.exp (A ρ v) - 1) / ρ ≤ v * Real.exp v := by
      have h1 : Real.exp (A ρ v) - 1 ≤ A ρ v * Real.exp (A ρ v) := exp_sub_one_le_mul_exp
      have hA_v : A ρ v ≤ v := by nlinarith [hρ.2]
      have h2 : A ρ v * Real.exp (A ρ v) ≤ (ρ * v) * Real.exp v :=
        mul_le_mul hA_le (Real.exp_le_exp.mpr hA_v) (Real.exp_nonneg _) (mul_nonneg hρ.1.le hv0.le)
      rw [div_le_iff₀ hρ.1]
      linarith
    have hquad : -(1 / 2) * v ^ 2 + v ≤ 1 + (-(1 / 4) * v ^ 2) := by
      nlinarith [sq_nonneg (v - 2)]
    calc F ρ v
        ≤ Real.exp (-(1 / 2) * v ^ 2) * (v * Real.exp v) :=
          mul_le_mul_of_nonneg_left hratio (Real.exp_nonneg _)
      _ = v * Real.exp (-(1 / 2) * v ^ 2 + v) := by rw [Real.exp_add]; ring
      _ ≤ v * Real.exp (1 + (-(1 / 4) * v ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) hv0.le
      _ = bound v := by simp only [bound, Real.exp_add]; ring
  have hF_lim : ∀ᵐ v ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun ρ : ℝ => F ρ v) (nhdsWithin 0 (Ioi 0))
        (nhds (v * Real.exp (-(1 / 2) * v ^ 2))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : 0 < v := mem_Ioi.mp hv
    have hρ_lim : Tendsto (fun ρ : ℝ => ρ) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hA_lim : Tendsto (fun ρ : ℝ => A ρ v) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (show Tendsto (fun ρ : ℝ => ρ * v) (nhdsWithin 0 (Ioi 0)) (nhds 0) by
          simpa using hρ_lim.mul_const v) ?_ ?_
      · filter_upwards [hIoo_mem] with ρ hρ; exact (hA_bounds hρ.1 hv0).1
      · filter_upwards [hIoo_mem] with ρ hρ; exact (hA_bounds hρ.1 hv0).2
    have hA_div_lim : Tendsto (fun ρ : ℝ => A ρ v / ρ) (nhdsWithin 0 (Ioi 0)) (nhds v) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (show Tendsto (fun ρ : ℝ => v - ρ) (nhdsWithin 0 (Ioi 0)) (nhds v) by
          simpa using tendsto_const_nhds.sub hρ_lim)
        tendsto_const_nhds ?_ ?_
      · filter_upwards [hIoo_mem] with ρ hρ
        have hrew : A ρ v / ρ = v - ρ * (1 - Real.exp (-v / ρ)) := by
          simp only [A]; field_simp [hρ.1.ne']
        rw [hrew]
        have hle1 : 1 - Real.exp (-v / ρ) ≤ 1 := by linarith [Real.exp_pos (-v / ρ)]
        nlinarith [hρ.1]
      · filter_upwards [hIoo_mem] with ρ hρ
        exact (div_le_iff₀ hρ.1).mpr (by linarith [(hA_bounds hρ.1 hv0).2])
    have hlo : Tendsto (fun ρ : ℝ => Real.exp (-(1 / 2) * v ^ 2) * (A ρ v / ρ))
        (nhdsWithin 0 (Ioi 0)) (nhds (v * Real.exp (-(1 / 2) * v ^ 2))) := by
      have h := hA_div_lim.const_mul (Real.exp (-(1 / 2) * v ^ 2))
      convert h using 2; ring
    have hhi : Tendsto (fun ρ : ℝ => Real.exp (-(1 / 2) * v ^ 2) * ((A ρ v / ρ) * Real.exp (A ρ v)))
        (nhdsWithin 0 (Ioi 0)) (nhds (v * Real.exp (-(1 / 2) * v ^ 2))) := by
      have h := (hA_div_lim.mul ((Real.continuous_exp.tendsto 0).comp hA_lim)).const_mul
        (Real.exp (-(1 / 2) * v ^ 2))
      have heq_lim : Real.exp (-(1 / 2) * v ^ 2) * (v * Real.exp 0) = v * Real.exp (-(1 / 2) * v ^ 2) := by
        rw [Real.exp_zero, mul_one, mul_comm]
      rw [heq_lim] at h
      exact h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hIoo_mem] with ρ hρ
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      apply div_le_div_of_nonneg_right _ hρ.1.le
      linarith [Real.add_one_le_exp (A ρ v)]
    · filter_upwards [hIoo_mem] with ρ hρ
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right exp_sub_one_le_mul_exp hρ.1.le
  have hDCT := tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound hbound_int hF_lim
  rw [integral_v_mul_exp_neg_half_sq] at hDCT
  refine hDCT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  exact (hrep ρ hρ).symm

/-! ### Conjunct 5: Cubic speedup limit `ρ → +∞` -/

private lemma integral_exp_neg_cube_eq_gamma :
    ∫ w in Ioi (0 : ℝ), Real.exp (-w ^ 3) = Real.Gamma (4 / 3) := by
  have hgam : Real.Gamma (4 / 3) = (1 / 3) * Real.Gamma (1 / 3) := by
    have h43 : (4 / 3 : ℝ) = 1 / 3 + 1 := by norm_num
    rw [h43, Real.Gamma_add_one (by norm_num)]
  rw [hgam, Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 1 / 3)]
  let g : ℝ → ℝ := fun y => Real.exp (-y) * y ^ ((1 / 3 : ℝ) - 1)
  have hsub := integral_comp_rpow_Ioi_of_pos (g := g) (p := (3 : ℝ)) (by norm_num)
  have hsimp : ∫ w in Ioi (0 : ℝ), ((3 : ℝ) * w ^ ((3 : ℝ) - 1)) • g (w ^ (3 : ℝ)) =
      3 * ∫ w in Ioi (0 : ℝ), Real.exp (-w ^ 3) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun w hw => ?_)
    have hw0 : 0 < w := mem_Ioi.mp hw
    simp only [g, smul_eq_mul]
    have hpow3 : w ^ (3 : ℝ) = w ^ (3 : ℕ) := by simp
    have hmul : w ^ ((3 : ℝ) - 1) * (w ^ (3 : ℝ)) ^ ((1 / 3 : ℝ) - 1) = 1 := by
      rw [← Real.rpow_mul hw0.le, ← Real.rpow_add hw0]
      have hexp : (3 : ℝ) - 1 + 3 * (1 / 3 - 1) = 0 := by norm_num
      rw [hexp, Real.rpow_zero]
    rw [hpow3]
    calc 3 * w ^ ((3 : ℝ) - 1) * (Real.exp (-w ^ 3) * (w ^ (3 : ℕ)) ^ ((1 / 3 : ℝ) - 1))
        = 3 * Real.exp (-w ^ 3) * (w ^ ((3 : ℝ) - 1) * (w ^ (3 : ℝ)) ^ ((1 / 3 : ℝ) - 1)) := by
          rw [hpow3]; ring
      _ = 3 * Real.exp (-w ^ 3) := by rw [hmul, mul_one]
  rw [hsimp] at hsub
  dsimp only [g] at hsub
  linarith

/-- **Theorem 4 (conjunct 5).** Cubic-speedup limit `(ρ^2 / 6)^{1/3} * dimlessWallTime ρ → Γ(4/3)`. -/
theorem dimlessWallTime_cubic_limit :
    Tendsto (fun ρ : ℝ => (ρ ^ 2 / 6) ^ ((1 : ℝ) / 3) * dimlessWallTime ρ)
      atTop (nhds (Real.Gamma (4 / 3))) := by
  let a : ℝ → ℝ := fun ρ => (ρ ^ 2 / 6) ^ ((1 : ℝ) / 3)
  let F : ℝ → ℝ → ℝ := fun ρ w => Real.exp (-6 * (a ρ) ^ 3 * hazardShape (w / a ρ))
  have ha_pos : ∀ {ρ : ℝ}, 0 < ρ → 0 < a ρ := fun hρ => Real.rpow_pos_of_pos (by positivity) _
  have ha_cube : ∀ {ρ : ℝ}, 0 < ρ → (a ρ) ^ 3 = ρ ^ 2 / 6 := by
    intro ρ hρ
    simp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have ha_top : Tendsto a atTop atTop := by
    have hsq : Tendsto (fun ρ : ℝ => ρ ^ 2 / 6) atTop atTop :=
      ((tendsto_pow_atTop (show 2 ≠ 0 by norm_num)).comp tendsto_id).atTop_div_const (by norm_num)
    exact (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp hsq
  have hrep : ∀ {ρ : ℝ}, 0 < ρ → a ρ * dimlessWallTime ρ = ∫ w in Ioi (0 : ℝ), F ρ w := by
    intro ρ hρ
    have ha0 : 0 < a ρ := ha_pos hρ
    have hcomp := integral_comp_mul_left_Ioi (F ρ) (0 : ℝ) ha0
    simp only [mul_zero, smul_eq_mul] at hcomp
    have hmul : a ρ * (∫ u in Ioi (0 : ℝ), F ρ (a ρ * u)) = ∫ w in Ioi (0 : ℝ), F ρ w := by
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ ha0.ne', one_mul]
    rw [← hmul]
    congr 1
    unfold dimlessWallTime
    refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
    simp only [F, hazardShape]
    have hdiv : a ρ * u / a ρ = u := mul_div_cancel_left₀ u ha0.ne'
    rw [hdiv, ha_cube hρ]
    congr 1
    ring
  let bound : ℝ → ℝ := fun w => Real.exp (3 / 5) * Real.exp (-(3 / 5) * w ^ 2)
  have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) :=
    ((integrable_exp_neg_mul_sq (show (0 : ℝ) < 3 / 5 by norm_num)).const_mul _).integrableOn
  have hev_a1 : ∀ᶠ ρ : ℝ in atTop, 1 ≤ a ρ ∧ 0 < ρ :=
    (ha_top.eventually_ge_atTop 1).and (eventually_gt_atTop 0)
  have hF_meas : ∀ᶠ ρ : ℝ in atTop,
      AEStronglyMeasurable (F ρ) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [hev_a1] with ρ _
    exact (show Continuous (fun w : ℝ => Real.exp (-6 * (a ρ) ^ 3 * hazardShape (w / a ρ))) by fun_prop).aestronglyMeasurable
  have hF_bound : ∀ᶠ ρ : ℝ in atTop,
      ∀ᵐ w ∂(volume.restrict (Ioi (0 : ℝ))), ‖F ρ w‖ ≤ bound w := by
    filter_upwards [hev_a1] with ρ ⟨ha1, hρ0⟩
    have ha0 : 0 < a ρ := lt_of_lt_of_le zero_lt_one ha1
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hw0 : 0 < w := mem_Ioi.mp hw
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    by_cases hw1 : w < 1
    · have h1 : F ρ w ≤ 1 := by
        simp only [F]
        rw [Real.exp_le_one_iff]
        have hnn := hazardShape_nonneg (div_nonneg hw0.le ha0.le)
        nlinarith [pow_nonneg ha0.le 3]
      calc F ρ w ≤ 1 := h1
        _ = Real.exp (3 / 5) * Real.exp (-(3 / 5)) := by rw [← Real.exp_add]; simp
        _ ≤ bound w := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
            nlinarith
    · have hw1' : 1 ≤ w := not_lt.mp hw1
      have hexp_ge : (3 / 5) * w ^ 2 ≤ 6 * (a ρ) ^ 3 * hazardShape (w / a ρ) := by
        by_cases hwa : w ≤ a ρ
        · have hu1 : w / a ρ ≤ 1 := (div_le_one ha0).mpr hwa
          have hh := hazardShape_ge_cube_div_eight (div_nonneg hw0.le ha0.le) hu1
          have hmul := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ 6 * (a ρ) ^ 3 by positivity)
          have hrew : 6 * (a ρ) ^ 3 * ((w / a ρ) ^ 3 / 8) = (3 / 4) * w ^ 3 := by
            rw [div_pow]; field_simp [ha0.ne']; ring
          rw [hrew] at hmul
          have hcube : (3 / 5) * w ^ 2 ≤ (3 / 4) * w ^ 3 := by nlinarith [sq_nonneg w]
          linarith
        · have hu1 : 1 ≤ w / a ρ := (one_le_div ha0).mpr (le_of_not_ge hwa)
          have hh := hazardShape_ge_sq_div_ten hu1
          have hmul := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ 6 * (a ρ) ^ 3 by positivity)
          have hrew : 6 * (a ρ) ^ 3 * ((w / a ρ) ^ 2 / 10) = (3 / 5) * a ρ * w ^ 2 := by
            rw [div_pow]; field_simp [ha0.ne']; ring
          rw [hrew] at hmul
          have hsq : (3 / 5) * w ^ 2 ≤ (3 / 5) * a ρ * w ^ 2 := by nlinarith [sq_nonneg w]
          linarith
      have h1le : 1 ≤ Real.exp (3 / 5) := by linarith [Real.add_one_le_exp (3 / 5 : ℝ)]
      calc F ρ w
          ≤ Real.exp (-(3 / 5) * w ^ 2) := by
            simp only [F]; apply Real.exp_le_exp.mpr; linarith
        _ = 1 * Real.exp (-(3 / 5) * w ^ 2) := (one_mul _).symm
        _ ≤ bound w := mul_le_mul_of_nonneg_right h1le (Real.exp_nonneg _)
  have hF_lim : ∀ᵐ w ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun ρ : ℝ => F ρ w) atTop (nhds (Real.exp (-w ^ 3))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hw0 : 0 < w := mem_Ioi.mp hw
    have hexp_lim : Tendsto (fun ρ : ℝ => 6 * (a ρ) ^ 3 * hazardShape (w / a ρ)) atTop (nhds (w ^ 3)) := by
      have hinv0 : Tendsto (fun ρ : ℝ => (a ρ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp ha_top
      have hlo : Tendsto (fun ρ : ℝ => w ^ 3 - (w ^ 4 / 4) * (a ρ)⁻¹) atTop (nhds (w ^ 3)) := by
        simpa using tendsto_const_nhds.sub (hinv0.const_mul (w ^ 4 / 4))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
        have ha0 := ha_pos hρ
        have hh := hazardShape_ge_cube_sub_quartic (div_nonneg hw0.le ha0.le)
        have hmul := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ 6 * (a ρ) ^ 3 by positivity)
        have hrew : 6 * (a ρ) ^ 3 * ((w / a ρ) ^ 3 / 6 - (w / a ρ) ^ 4 / 24) =
            w ^ 3 - (w ^ 4 / 4) * (a ρ)⁻¹ := by
          rw [div_pow, div_pow]; field_simp [ha0.ne']; ring
        linarith
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
        have ha0 := ha_pos hρ
        have hh := hazardShape_le_cube (div_nonneg hw0.le ha0.le)
        have hmul := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ 6 * (a ρ) ^ 3 by positivity)
        have hrew : 6 * (a ρ) ^ 3 * ((w / a ρ) ^ 3 / 6) = w ^ 3 := by
          rw [div_pow]; field_simp [ha0.ne']
        linarith
    have hneg := hexp_lim.neg
    have hcomp := (Real.continuous_exp.tendsto (-w ^ 3)).comp hneg
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ _
    simp only [F, Function.comp_apply]
    congr 1; ring
  have hDCT := tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound hbound_int hF_lim
  rw [integral_exp_neg_cube_eq_gamma] at hDCT
  refine hDCT.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
  exact (hrep hρ).symm

/-! ### Conjunct 6: Finite-`ρ` threshold `dimlessWallTime ρ < 1` for `4 ≤ ρ` -/

private lemma exp_neg_le_inv_add_one {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])

private lemma integral_exp_neg_eight_shift :
    ∫ u in Ioi (1 : ℝ), Real.exp (-8 * (u - 1)) = 1 / 8 := by
  let F : ℝ → ℝ := fun u => -(1 / 8) * Real.exp (-8 * (u - 1))
  have hderiv : ∀ u ∈ Ici (1 : ℝ), HasDerivAt F (Real.exp (-8 * (u - 1))) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => -8 * (x - 1)) (-8) u := by
      simpa using ((hasDerivAt_id u).sub_const (1 : ℝ)).const_mul (-8 : ℝ)
    convert h1.exp.const_mul (-(1 / 8) : ℝ) using 1
    ring
  have hnn : ∀ u ∈ Ioi (1 : ℝ), 0 ≤ Real.exp (-8 * (u - 1)) := fun _ _ => Real.exp_nonneg _
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hbot : Tendsto (fun u : ℝ => -8 * (u - 1)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num) (tendsto_id.atTop_add tendsto_const_nhds)
    simpa [F] using (Real.tendsto_exp_atBot.comp hbot).const_mul (-(1 / 8) : ℝ)
  have hFTC := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim
  simp only [F, sub_self, mul_zero, Real.exp_zero, mul_one, sub_neg_eq_add, zero_add] at hFTC
  exact hFTC

/-- **Theorem 4 (conjunct 6).** For all `ρ ≥ 4`, `dimlessWallTime ρ < 1`. -/
theorem dimlessWallTime_lt_one_of_four_le (ρ : ℝ) (hρ : 4 ≤ ρ) : dimlessWallTime ρ < 1 := by
  have hρ0 : 0 < ρ := by linarith
  -- Antitonicity in `ρ > 0`: `dimlessWallTime ρ ≤ dimlessWallTime 4`.
  have hanti : dimlessWallTime ρ ≤ dimlessWallTime 4 := by
    unfold dimlessWallTime
    refine setIntegral_mono_on (integrableOn_exp_neg_sq_hazardShape hρ0)
      (integrableOn_exp_neg_sq_hazardShape (by norm_num)) measurableSet_Ioi ?_
    intro u hu
    apply Real.exp_le_exp.mpr
    have hnn := hazardShape_nonneg (mem_Ioi.mp hu).le
    have hsq : (4 : ℝ) ^ 2 ≤ ρ ^ 2 := by nlinarith
    simp only [hazardShape] at hnn ⊢
    nlinarith
  refine lt_of_le_of_lt hanti ?_
  -- Split `Ioi 0 = Ioc 0 (1/2) ∪ Ioc (1/2) (3/4) ∪ Ioc (3/4) 1 ∪ Ioi 1`.
  let f : ℝ → ℝ := fun u => Real.exp (-(4 : ℝ) ^ 2 * hazardShape u)
  have hf_int : IntegrableOn f (Ioi (0 : ℝ)) := integrableOn_exp_neg_sq_hazardShape (by norm_num)
  have hsplit1 : Ioi (0 : ℝ) = Ioc 0 (1 / 2) ∪ Ioi (1 / 2) := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  have hsplit2 : Ioi (1 / 2 : ℝ) = Ioc (1 / 2) (3 / 4) ∪ Ioi (3 / 4) :=
    (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  have hsplit3 : Ioi (3 / 4 : ℝ) = Ioc (3 / 4) 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  have hint_half : IntegrableOn f (Ioi (1 / 2 : ℝ)) := hf_int.mono_set (Ioi_subset_Ioi (by norm_num))
  have hint_34 : IntegrableOn f (Ioi (3 / 4 : ℝ)) := hf_int.mono_set (Ioi_subset_Ioi (by norm_num))
  have hint_1 : IntegrableOn f (Ioi (1 : ℝ)) := hf_int.mono_set (Ioi_subset_Ioi (by norm_num))
  have hint_c1 : IntegrableOn f (Ioc (0 : ℝ) (1 / 2)) :=
    hf_int.mono_set (fun x hx => hx.1)
  have hint_c2 : IntegrableOn f (Ioc (1 / 2 : ℝ) (3 / 4)) :=
    hint_half.mono_set (fun x hx => hx.1)
  have hint_c3 : IntegrableOn f (Ioc (3 / 4 : ℝ) 1) :=
    hint_34.mono_set (fun x hx => hx.1)
  have hdecomp : dimlessWallTime 4 =
      (∫ u in Ioc (0 : ℝ) (1 / 2), f u) +
      (∫ u in Ioc (1 / 2 : ℝ) (3 / 4), f u) +
      (∫ u in Ioc (3 / 4 : ℝ) 1, f u) +
      (∫ u in Ioi (1 : ℝ), f u) := by
    change ∫ u in Ioi (0 : ℝ), f u = _
    rw [hsplit1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_c1 hint_half,
      hsplit2, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_c2 hint_34,
      hsplit3, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_c3 hint_1]
    ring
  have hp1 : ∫ u in Ioc (0 : ℝ) (1 / 2), f u ≤ 1 / 2 := by
    have hconst : ∫ _u in Ioc (0 : ℝ) (1 / 2), (1 : ℝ) = 1 / 2 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]; norm_num
    calc ∫ u in Ioc (0 : ℝ) (1 / 2), f u
        ≤ ∫ _u in Ioc (0 : ℝ) (1 / 2), (1 : ℝ) :=
          setIntegral_mono_on hint_c1 (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            measurableSet_Ioc (fun u hu => by
              simp only [f]
              rw [Real.exp_le_one_iff]
              have := hazardShape_nonneg hu.1.le
              nlinarith)
      _ = 1 / 2 := hconst
  have hp2 : ∫ u in Ioc (1 / 2 : ℝ) (3 / 4), f u ≤ 1 / 5 := by
    have hconst : ∫ _u in Ioc (1 / 2 : ℝ) (3 / 4), (4 / 5 : ℝ) = 1 / 5 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]; norm_num
    calc ∫ u in Ioc (1 / 2 : ℝ) (3 / 4), f u
        ≤ ∫ _u in Ioc (1 / 2 : ℝ) (3 / 4), (4 / 5 : ℝ) :=
          setIntegral_mono_on hint_c2 (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            measurableSet_Ioc (fun u hu => by
              have hh := hazardShape_ge_cube_div_eight (u := u) (by linarith [hu.1]) (by linarith [hu.2])
              have hu3 : (1 / 8 : ℝ) ≤ u ^ 3 := by nlinarith [hu.1, sq_nonneg u]
              have hexp : -(4 : ℝ) ^ 2 * hazardShape u ≤ -(1 / 4 : ℝ) := by nlinarith
              have hinv : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
                have := exp_neg_le_inv_add_one (show (0 : ℝ) ≤ 1 / 4 by norm_num)
                linarith
              exact le_trans (Real.exp_le_exp.mpr hexp) hinv)
      _ = 1 / 5 := hconst
  have hp3 : ∫ u in Ioc (3 / 4 : ℝ) 1, f u ≤ 8 / 59 := by
    have hconst : ∫ _u in Ioc (3 / 4 : ℝ) 1, (32 / 59 : ℝ) = 8 / 59 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]; norm_num
    calc ∫ u in Ioc (3 / 4 : ℝ) 1, f u
        ≤ ∫ _u in Ioc (3 / 4 : ℝ) 1, (32 / 59 : ℝ) :=
          setIntegral_mono_on hint_c3 (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            measurableSet_Ioc (fun u hu => by
              have hh := hazardShape_ge_cube_div_eight (by linarith [hu.1]) hu.2
              have hu3 : (27 / 64 : ℝ) ≤ u ^ 3 := by nlinarith [hu.1, sq_nonneg u]
              have hexp : -(4 : ℝ) ^ 2 * hazardShape u ≤ -(27 / 32 : ℝ) := by nlinarith
              have hinv : Real.exp (-(27 / 32 : ℝ)) ≤ 32 / 59 := by
                have := exp_neg_le_inv_add_one (show (0 : ℝ) ≤ 27 / 32 by norm_num)
                linarith
              exact le_trans (Real.exp_le_exp.mpr hexp) hinv)
      _ = 8 / 59 := hconst
  have hp4 : ∫ u in Ioi (1 : ℝ), f u ≤ 1 / 8 := by
    rw [← integral_exp_neg_eight_shift]
    have hint_exp : IntegrableOn (fun u : ℝ => Real.exp (-8 * (u - 1))) (Ioi (1 : ℝ)) := by
      let F : ℝ → ℝ := fun u => -(1 / 8) * Real.exp (-8 * (u - 1))
      have hderiv : ∀ u ∈ Ici (1 : ℝ), HasDerivAt F (Real.exp (-8 * (u - 1))) u := by
        intro u _
        have h1 : HasDerivAt (fun x : ℝ => -8 * (x - 1)) (-8) u := by
          simpa using ((hasDerivAt_id u).sub_const (1 : ℝ)).const_mul (-8 : ℝ)
        convert h1.exp.const_mul (-(1 / 8) : ℝ) using 1; ring
      have hlim : Tendsto F atTop (𝓝 0) := by
        have hbot : Tendsto (fun u : ℝ => -8 * (u - 1)) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (by norm_num) (tendsto_id.atTop_add tendsto_const_nhds)
        simpa [F] using (Real.tendsto_exp_atBot.comp hbot).const_mul (-(1 / 8) : ℝ)
      exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun _ _ => Real.exp_nonneg _) hlim
    refine setIntegral_mono_on hint_1 hint_exp measurableSet_Ioi (fun u hu => ?_)
    have hu1 : 1 ≤ u := (mem_Ioi.mp hu).le
    have hh := hazardShape_ge_shifted_quad hu1
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ 2 * (2 * (u - 1) - 1) ^ 2 := by positivity
    nlinarith
  rw [hdecomp]
  linarith

end
end VowParallelCollision
