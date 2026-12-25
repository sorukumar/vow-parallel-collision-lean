/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import VowParallelCollision.M2.CycleTrappingExact
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Schulte–Geers Lower Bound and Continuum Phase Transition

Proves Theorem 3, conjuncts (iii) and (iv):
- Non-asymptotic lower bound `1 - √(π/2) * (d / √N) - 2 d / N ≤ pTrapFormula N d`.
- Continuum limit `pTrapFormula N (d N) → ∫_{Ioi 0} u exp(-c u - u^2 / 2) du` when `d N / √N → c > 0`,
  together with the exact integration-by-parts identity
  `∫_{Ioi 0} u exp(-c u - u^2 / 2) du = 1 - c ∫_{Ioi 0} exp(-c u - u^2 / 2) du`.
-/

@[expose] public section

namespace VowParallelCollision

open scoped BigOperators Classical Topology
open Filter MeasureTheory Set
noncomputable section

private lemma sum_Icc_nat_cast (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, (j : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    push_cast
    ring

lemma qProd_le_one {N d k : ℕ} (hN : 1 ≤ N) : qProd N d k ≤ 1 := by
  unfold qProd
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  calc ∏ j ∈ Finset.Icc 1 (k - 1), (((N - d - j : ℕ) : ℝ) / (N : ℝ))
      ≤ ∏ _j ∈ Finset.Icc 1 (k - 1), (1 : ℝ) := by
        refine prod_le_prod_nonneg _ (fun _ _ => by positivity) (fun j _ => ?_)
        rw [div_le_one hNpos]
        exact_mod_cast (by omega : N - d - j ≤ N)
    _ = 1 := by simp

/-- Exponential upper bound `qProd N d k ≤ exp(-k(k - 1) / (2 N))` for `1 ≤ k ≤ N - d`. -/
lemma qProd_le_exp_tri {N d k : ℕ} (hN : 1 ≤ N) (hk1 : 1 ≤ k) (hkM : k ≤ N - d) :
    qProd N d k ≤ Real.exp (-((k : ℝ) * ((k : ℝ) - 1)) / (2 * (N : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  unfold qProd
  have hstep : ∀ j ∈ Finset.Icc 1 (k - 1),
      (((N - d - j : ℕ) : ℝ) / (N : ℝ)) ≤ Real.exp (-(j : ℝ) / (N : ℝ)) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have hdj : d + j ≤ N := by omega
    have hsub : ((N - d - j : ℕ) : ℝ) = (N : ℝ) - (d : ℝ) - (j : ℝ) := by
      have : N - d - j = N - (d + j) := by omega
      rw [this, Nat.cast_sub hdj, Nat.cast_add]; ring
    have h1 : (((N - d - j : ℕ) : ℝ) / (N : ℝ)) ≤ 1 - (j : ℝ) / (N : ℝ) := by
      rw [hsub, sub_div, sub_div, div_self hNpos.ne']
      have : (0 : ℝ) ≤ (d : ℝ) / (N : ℝ) := by positivity
      linarith
    have h2 : 1 - (j : ℝ) / (N : ℝ) ≤ Real.exp (-(j : ℝ) / (N : ℝ)) := by
      have hexp := Real.add_one_le_exp (-(j : ℝ) / (N : ℝ))
      rw [neg_div] at hexp ⊢
      linarith
    exact le_trans h1 h2
  calc ∏ j ∈ Finset.Icc 1 (k - 1), (((N - d - j : ℕ) : ℝ) / (N : ℝ))
      ≤ ∏ j ∈ Finset.Icc 1 (k - 1), Real.exp (-(j : ℝ) / (N : ℝ)) :=
        prod_le_prod_nonneg _ (fun _ _ => by positivity) hstep
    _ = Real.exp (∑ j ∈ Finset.Icc 1 (k - 1), (-(j : ℝ) / (N : ℝ))) := (Real.exp_sum _ _).symm
    _ = Real.exp (-((k : ℝ) * ((k : ℝ) - 1)) / (2 * (N : ℝ))) := by
        congr 1
        have hsum : ∑ j ∈ Finset.Icc 1 (k - 1), (-(j : ℝ) / (N : ℝ)) =
            -(∑ j ∈ Finset.Icc 1 (k - 1), (j : ℝ)) / (N : ℝ) := by
          simp_rw [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
        rw [hsum, sum_Icc_nat_cast]
        have hkcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
        rw [hkcast]
        ring

private lemma sum_adjacent_intervalIntegrals {g : ℝ → ℝ} (hg : Continuous g) :
    ∀ M : ℕ, 1 ≤ M →
      ∑ k ∈ Finset.Icc 2 M, ∫ x in ((k - 2 : ℕ) : ℝ)..((k - 1 : ℕ) : ℝ), g x =
        ∫ x in (0 : ℝ)..((M - 1 : ℕ) : ℝ), g x := by
  intro M hM
  induction M with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      set n := m' + 1
      have hn : 1 ≤ n := by omega
      have hIcc : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : n + 1 ∉ Finset.Icc 2 n := by simp
      rw [hIcc, Finset.sum_insert hnot, ih hn]
      have hsub1 : n + 1 - 2 = n - 1 := by omega
      have hsub2 : n + 1 - 1 = n := by omega
      rw [hsub1, hsub2, add_comm]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

/-- **Theorem 3 (conjunct 3).** Quantitative Schulte–Geers lower bound on `pTrapFormula N d`. -/
theorem one_sub_schulte_geers_le_pTrapFormula (N d : ℕ) (hN : 1 ≤ N) (hd : d ≤ N) :
    1 - Real.sqrt (Real.pi / 2) * ((d : ℝ) / Real.sqrt (N : ℝ)) - 2 * (d : ℝ) / (N : ℝ) ≤
      pTrapFormula N d := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  by_cases hd0 : d = 0
  · subst hd0
    have h1 := one_sub_pTrapA_eq (show 0 < N by omega)
    simp only [Nat.cast_zero, zero_div, zero_mul] at h1
    have hpA : pTrapA N 0 = 1 := by linarith
    rw [pTrapFormula_eq_one_sub_sq_mul_pTrapA hN hd, hpA]
    simp
  by_cases hdN : d = N
  · subst hdN
    have h0 : pTrapFormula d d = 0 := by
      rw [pTrapFormula_eq_one_sub_sq_mul_pTrapA hN le_rfl]
      simp [hNpos.ne']
    rw [h0]
    have hpi : 0 ≤ Real.sqrt (Real.pi / 2) * ((d : ℝ) / Real.sqrt (d : ℝ)) := by positivity
    have hdiv : 2 * (d : ℝ) / (d : ℝ) = 2 := by field_simp [hNpos.ne']
    linarith
  have hd_lt : d < N := by omega
  have hM : 1 ≤ N - d := by omega
  let b : ℝ := 1 / (2 * (N : ℝ))
  have hb_pos : 0 < b := by positivity
  let g : ℝ → ℝ := fun x => Real.exp (-b * x ^ 2)
  have hg_cont : Continuous g := by fun_prop
  have hterm : ∀ k ∈ Finset.Icc 2 (N - d),
      qProd N d k ≤ ∫ x in ((k - 2 : ℕ) : ℝ)..((k - 1 : ℕ) : ℝ), g x := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hle : ((k - 2 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k - 2 ≤ k - 1)
    have hconst : Real.exp (-((k : ℝ) * ((k : ℝ) - 1)) / (2 * (N : ℝ))) =
        ∫ _x in ((k - 2 : ℕ) : ℝ)..((k - 1 : ℕ) : ℝ),
          Real.exp (-((k : ℝ) * ((k : ℝ) - 1)) / (2 * (N : ℝ))) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hdiff : ((k - 1 : ℕ) : ℝ) - ((k - 2 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k)]
        push_cast; ring
      rw [hdiff, one_mul]
    refine le_trans (qProd_le_exp_tri hN (by omega) hk.2) ?_
    rw [hconst]
    refine intervalIntegral.integral_mono_on hle intervalIntegrable_const (hg_cont.intervalIntegrable _ _) ?_
    intro x hx
    apply Real.exp_le_exp.mpr
    have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg _) hx.1
    have hxk : x ≤ (k : ℝ) - 1 := by
      have := hx.2
      rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hsq : x ^ 2 ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
    have hmul : b * x ^ 2 ≤ b * ((k : ℝ) * ((k : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hsq hb_pos.le
    change -((k : ℝ) * ((k : ℝ) - 1)) / (2 * (N : ℝ)) ≤ -b * x ^ 2
    have hrew : -((k : ℝ) * ((k : ℝ) - 1)) / (2 * (N : ℝ)) = -(b * ((k : ℝ) * ((k : ℝ) - 1))) := by
      simp only [b]; ring
    rw [hrew]
    linarith
  have hsum_le : ∑ k ∈ Finset.Icc 1 (N - d), qProd N d k ≤ 1 + Real.sqrt (Real.pi / 2) * Real.sqrt (N : ℝ) := by
    have hIcc : Finset.Icc 1 (N - d) = insert 1 (Finset.Icc 2 (N - d)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 (N - d) := by simp
    rw [hIcc, Finset.sum_insert hnot, qProd_one]
    have hsum2 : ∑ k ∈ Finset.Icc 2 (N - d), qProd N d k ≤
        ∫ x in (0 : ℝ)..((N - d - 1 : ℕ) : ℝ), g x := by
      rw [← sum_adjacent_intervalIntegrals hg_cont (N - d) hM]
      exact Finset.sum_le_sum hterm
    have hint_le : ∫ x in (0 : ℝ)..((N - d - 1 : ℕ) : ℝ), g x ≤ ∫ x in Ioi (0 : ℝ), g x := by
      rw [intervalIntegral.integral_of_le (Nat.cast_nonneg _)]
      refine setIntegral_mono_set (integrable_exp_neg_mul_sq hb_pos).integrableOn ?_ ?_
      · exact Eventually.of_forall (fun x => Real.exp_nonneg _)
      · exact Eventually.of_forall (fun x hx => hx.1)
    have hgauss : ∫ x in Ioi (0 : ℝ), g x = Real.sqrt (Real.pi / 2) * Real.sqrt (N : ℝ) := by
      change ∫ x in Ioi (0 : ℝ), Real.exp (-b * x ^ 2) = _
      rw [integral_gaussian_Ioi b]
      have hsq_eq : (Real.sqrt (Real.pi / b) / 2) ^ 2 = (Real.sqrt (Real.pi / 2) * Real.sqrt (N : ℝ)) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity)]
        simp only [b]
        field_simp [hNpos.ne']
      have h1 : 0 ≤ Real.sqrt (Real.pi / b) / 2 := by positivity
      have h2 : 0 ≤ Real.sqrt (Real.pi / 2) * Real.sqrt (N : ℝ) := by positivity
      nlinarith
    linarith
  have h1subA : 1 - pTrapA N d ≤ Real.sqrt (Real.pi / 2) * ((d : ℝ) / Real.sqrt (N : ℝ)) + (d : ℝ) / (N : ℝ) := by
    rw [one_sub_pTrapA_eq hd_lt]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ (d : ℝ) / (N : ℝ) by positivity)
    have hsimp : ((d : ℝ) / (N : ℝ)) * (1 + Real.sqrt (Real.pi / 2) * Real.sqrt (N : ℝ)) =
        Real.sqrt (Real.pi / 2) * ((d : ℝ) / Real.sqrt (N : ℝ)) + (d : ℝ) / (N : ℝ) := by
      have hsqrt_pos : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
      have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
      field_simp [hNpos.ne', hsqrt_pos.ne']
      calc Real.sqrt (N : ℝ) * (1 + Real.sqrt (Real.pi / 2) * Real.sqrt (N : ℝ))
          = Real.sqrt (N : ℝ) ^ 2 * Real.sqrt (Real.pi / 2) + Real.sqrt (N : ℝ) := by ring
        _ = (N : ℝ) * Real.sqrt (Real.pi / 2) + Real.sqrt (N : ℝ) := by rw [hsq]
        _ = (N : ℝ) * Real.sqrt (Real.pi / 2) + Real.sqrt (N : ℝ) := rfl
      -- note: `field_simp` left `√(N) * (1 + √(π/2) * √(N)) = N * √(π/2) + √(N)`.
    linarith
  rw [pTrapFormula_eq_one_sub_sq_mul_pTrapA hN hd]
  have hdN_le : (d : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hd)
  have hsq_le : ((d : ℝ) / (N : ℝ)) ^ 2 * pTrapA N d ≤ (d : ℝ) / (N : ℝ) := by
    have h1 : ((d : ℝ) / (N : ℝ)) ^ 2 ≤ (d : ℝ) / (N : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (d : ℝ) / (N : ℝ) by positivity]
    have h2 : ((d : ℝ) / (N : ℝ)) ^ 2 * pTrapA N d ≤ ((d : ℝ) / (N : ℝ)) ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left (pTrapA_le_one hd) (sq_nonneg _)
    linarith
  have hdist : (1 - ((d : ℝ) / (N : ℝ)) ^ 2) * pTrapA N d =
      pTrapA N d - ((d : ℝ) / (N : ℝ)) ^ 2 * pTrapA N d := by ring
  have h2d : 2 * (d : ℝ) / (N : ℝ) = (d : ℝ) / (N : ℝ) + (d : ℝ) / (N : ℝ) := by ring
  linarith

/-! ### Integration-by-parts identity and continuum limit -/

/-- **Theorem 3 (conjunct 4b).** Integration-by-parts identity for the continuum trapping density. -/
theorem integral_u_mul_exp_eq {c : ℝ} (hc : 0 < c) :
    (∫ u in Ioi (0 : ℝ), u * Real.exp (-c * u - u ^ 2 / 2)) =
      1 - c * ∫ u in Ioi (0 : ℝ), Real.exp (-c * u - u ^ 2 / 2) := by
  let F : ℝ → ℝ := fun u => -Real.exp (-c * u - u ^ 2 / 2)
  let F' : ℝ → ℝ := fun u => (u + c) * Real.exp (-c * u - u ^ 2 / 2)
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F (F' u) u := by
    intro u _
    have hpoly : HasDerivAt (fun x : ℝ => -c * x - x ^ 2 / 2) (-c - u) u := by
      have h1 : HasDerivAt (fun x : ℝ => -c * x) (-c) u := by
        simpa using (hasDerivAt_id u).const_mul (-c)
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := by
        have hp := (hasDerivAt_pow 2 u).div_const 2
        convert hp using 1
        ring
      exact h1.sub h2
    have hexp := hpoly.exp.neg
    convert hexp using 1
    simp only [F']
    ring
  have hF'_nonneg : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ F' u := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    exact mul_nonneg (by linarith) (Real.exp_nonneg _)
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    have hpoly_bot : Tendsto (fun u : ℝ => -c * u - u ^ 2 / 2) atTop atBot := by
      have hlin : Tendsto (fun u : ℝ => -c * u) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      refine tendsto_atBot_mono' atTop ?_ hlin
      exact Eventually.of_forall (fun u => by nlinarith [sq_nonneg u])
    have hexp0 : Tendsto (fun u : ℝ => Real.exp (-c * u - u ^ 2 / 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hpoly_bot
    simpa [F] using hexp0.neg
  have hFTC : ∫ u in Ioi (0 : ℝ), F' u = 0 - F 0 :=
    integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hF'_nonneg hF_tendsto
  have hF0 : 0 - F 0 = 1 := by simp [F]
  rw [hF0] at hFTC
  have hint_exp : IntegrableOn (fun u : ℝ => Real.exp (-c * u - u ^ 2 / 2)) (Ioi (0 : ℝ)) := by
    refine Integrable.mono' (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)).integrableOn ?_ ?_
    · exact (by fun_prop : Continuous fun u : ℝ => Real.exp (-c * u - u ^ 2 / 2)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := mem_Ioi.mp hu
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      apply Real.exp_le_exp.mpr
      nlinarith
  have hint_F' : IntegrableOn F' (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hF'_nonneg hF_tendsto
  have hint_u : IntegrableOn (fun u : ℝ => u * Real.exp (-c * u - u ^ 2 / 2)) (Ioi (0 : ℝ)) := by
    have heq : (fun u : ℝ => u * Real.exp (-c * u - u ^ 2 / 2)) =
        fun u => F' u - c * Real.exp (-c * u - u ^ 2 / 2) := by
      ext u; simp only [F']; ring
    rw [heq]
    exact hint_F'.sub (hint_exp.const_mul c)
  have hsplit : (∫ u in Ioi (0 : ℝ), F' u) =
      (∫ u in Ioi (0 : ℝ), u * Real.exp (-c * u - u ^ 2 / 2)) +
        c * ∫ u in Ioi (0 : ℝ), Real.exp (-c * u - u ^ 2 / 2) := by
    have hfun : F' = fun u => u * Real.exp (-c * u - u ^ 2 / 2) + c * Real.exp (-c * u - u ^ 2 / 2) := by
      ext u; simp only [F']; ring
    rw [hfun, integral_add hint_u (hint_exp.const_mul c), integral_const_mul]
  linarith

private lemma log_one_sub_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -x - x ^ 2 ≤ Real.log (1 - x) := by
  let g : ℝ → ℝ := fun t => Real.log (1 - t) + t + t ^ 2
  have hg_mono : MonotoneOn g (Icc (0 : ℝ) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1 / 2)) ?_ ?_ ?_
    · refine ContinuousOn.add (ContinuousOn.add ?_ continuousOn_id) (continuousOn_pow 2)
      refine ContinuousOn.log (continuousOn_const.sub continuousOn_id) (fun t ht => ?_)
      linarith [ht.2]
    · intro t ht
      rw [interior_Icc] at ht
      have h1t : 1 - t ≠ 0 := by linarith [ht.2]
      have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
        simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).log h1t
      have hd2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact ((hd1.add (hasDerivAt_id t)).add hd2).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := ht.1
      have ht_lt : t < 1 / 2 := ht.2
      have h1t : 0 < 1 - t := by linarith
      have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
        simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).log h1t.ne'
      have hd2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hdg : HasDerivAt g (-1 / (1 - t) + 1 + 2 * t) t :=
        (hd1.add (hasDerivAt_id t)).add hd2
      rw [hdg.deriv]
      have hrew : -1 / (1 - t) + 1 + 2 * t = t * (1 - 2 * t) / (1 - t) := by
        field_simp [h1t.ne']; ring
      rw [hrew]
      exact div_nonneg (mul_nonneg ht0.le (by linarith)) h1t.le
  have hge := hg_mono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  simp only [g, sub_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero] at hge
  linarith

/-- Step-function embedding of `N^{-1/2} ∑_{k=1}^{N-d} qProd N d k` on `(0, ∞)`. -/
private def trapStepSum (N d : ℕ) (u : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (N - d),
    Set.indicator (Ico ((m : ℝ) / Real.sqrt (N : ℝ)) (((m : ℝ) + 1) / Real.sqrt (N : ℝ)))
      (fun _ => qProd N d (m + 1)) u

private lemma trapStepSum_eval {N d : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu : 0 ≤ u) :
    trapStepSum N d u =
      if Nat.floor (u * Real.sqrt (N : ℝ)) < N - d then
        qProd N d (Nat.floor (u * Real.sqrt (N : ℝ)) + 1)
      else 0 := by
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by positivity)
  set m₀ := Nat.floor (u * Real.sqrt (N : ℝ))
  have hm₀_mem : u ∈ Ico ((m₀ : ℝ) / Real.sqrt (N : ℝ)) (((m₀ : ℝ) + 1) / Real.sqrt (N : ℝ)) := by
    refine ⟨(div_le_iff₀ hsqrt_pos).mpr (Nat.floor_le (mul_nonneg hu hsqrt_pos.le)),
      (lt_div_iff₀ hsqrt_pos).mpr (Nat.lt_floor_add_one _)⟩
  have huniq : ∀ m : ℕ,
      u ∈ Ico ((m : ℝ) / Real.sqrt (N : ℝ)) (((m : ℝ) + 1) / Real.sqrt (N : ℝ)) ↔ m = m₀ := by
    intro m
    constructor
    · intro ⟨h1, h2⟩
      have h1' : (m : ℝ) ≤ u * Real.sqrt (N : ℝ) := (div_le_iff₀ hsqrt_pos).mp h1
      have h2' : u * Real.sqrt (N : ℝ) < (m : ℝ) + 1 := (lt_div_iff₀ hsqrt_pos).mp h2
      exact (Nat.floor_eq_iff (mul_nonneg hu hsqrt_pos.le)).mpr ⟨h1', h2'⟩ |>.symm
    · rintro rfl; exact hm₀_mem
  unfold trapStepSum
  split_ifs with hlt
  · rw [Finset.sum_eq_single m₀]
    · simp [hm₀_mem]
    · intro m _ hne
      have hnot : u ∉ Ico ((m : ℝ) / Real.sqrt (N : ℝ)) (((m : ℝ) + 1) / Real.sqrt (N : ℝ)) := by
        rw [huniq]; exact hne
      simp [hnot]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hlt) hnot
  · refine Finset.sum_eq_zero (fun m hm => ?_)
    have hnot : u ∉ Ico ((m : ℝ) / Real.sqrt (N : ℝ)) (((m : ℝ) + 1) / Real.sqrt (N : ℝ)) := by
      rw [huniq]
      have := Finset.mem_range.mp hm
      omega
    simp [hnot]

private lemma integral_trapStepSum {N d : ℕ} (hN : 1 ≤ N) :
    ∫ u in Ioi (0 : ℝ), trapStepSum N d u =
      (1 / Real.sqrt (N : ℝ)) * ∑ k ∈ Finset.Icc 1 (N - d), qProd N d k := by
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [← integral_Ici_eq_integral_Ioi]
  unfold trapStepSum
  have hint_m : ∀ m ∈ Finset.range (N - d),
      IntegrableOn
        (Set.indicator (Ico ((m : ℝ) / Real.sqrt (N : ℝ)) (((m : ℝ) + 1) / Real.sqrt (N : ℝ)))
          (fun _ => qProd N d (m + 1))) (Ici (0 : ℝ)) := by
    intro m _
    have hconst : IntegrableOn (fun _ : ℝ => qProd N d (m + 1))
        (Ico ((m : ℝ) / Real.sqrt (N : ℝ)) (((m : ℝ) + 1) / Real.sqrt (N : ℝ))) :=
      integrableOn_const (hs := measure_Ico_lt_top.ne)
    exact (hconst.integrable_indicator measurableSet_Ico).integrableOn
  rw [integral_finsetSum _ hint_m]
  have hterm : ∀ m ∈ Finset.range (N - d),
      ∫ u in Ici (0 : ℝ),
        Set.indicator (Ico ((m : ℝ) / Real.sqrt (N : ℝ)) (((m : ℝ) + 1) / Real.sqrt (N : ℝ)))
          (fun _ => qProd N d (m + 1)) u =
        (1 / Real.sqrt (N : ℝ)) * qProd N d (m + 1) := by
    intro m _
    rw [setIntegral_indicator measurableSet_Ico]
    have hsub : Ico ((m : ℝ) / Real.sqrt (N : ℝ)) (((m : ℝ) + 1) / Real.sqrt (N : ℝ)) ⊆ Ici (0 : ℝ) := by
      intro x hx
      exact le_trans (by positivity) hx.1
    rw [inter_eq_right.mpr hsub, setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le]
    · have hdiff : (((m : ℝ) + 1) / Real.sqrt (N : ℝ)) - ((m : ℝ) / Real.sqrt (N : ℝ)) =
          1 / Real.sqrt (N : ℝ) := by ring
      rw [hdiff]
    · apply div_le_div_of_nonneg_right _ hsqrt_pos.le; linarith
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_range] at hm; simp only [Finset.mem_Icc]; omega
  · intro a _ b _ hab; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

/-- **Theorem 3 (conjunct 4a).** Continuum phase transition of `pTrapFormula N (d N)`. -/
theorem pTrapFormula_tendsto_continuum (c : ℝ) (d : ℕ → ℕ) (hc : 0 < c)
    (hd_le : ∀ᶠ N in atTop, d N ≤ N)
    (hd_lim : Tendsto (fun N : ℕ => (d N : ℝ) / Real.sqrt (N : ℝ)) atTop (nhds c)) :
    Tendsto (fun N : ℕ => pTrapFormula N (d N)) atTop
      (nhds (∫ u in Ioi (0 : ℝ), u * Real.exp (-c * u - u ^ 2 / 2))) := by
  have hsqrt_top : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_sqrt_0 : Tendsto (fun N : ℕ => (Real.sqrt (N : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsqrt_top
  have hd_div_N_0 : Tendsto (fun N : ℕ => (d N : ℝ) / (N : ℝ)) atTop (nhds 0) := by
    have hmul : Tendsto (fun N : ℕ => ((d N : ℝ) / Real.sqrt (N : ℝ)) * (Real.sqrt (N : ℝ))⁻¹)
        atTop (nhds (c * 0)) := hd_lim.mul hinv_sqrt_0
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
    have hs0 : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
    field_simp [hNpos.ne', hs0]
    nlinarith
  -- Step 1: Dominated convergence for `trapStepSum N (d N) → exp(-c u - u^2 / 2)` on `Ioi 0`.
  let bound : ℝ → ℝ := fun u => Real.exp (1 / 8) * Real.exp (-(1 / 8) * u ^ 2)
  have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) :=
    ((integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 8 by norm_num)).const_mul _).integrableOn
  have hF_meas : ∀ᶠ N in atTop,
      AEStronglyMeasurable (trapStepSum N (d N)) (volume.restrict (Ioi (0 : ℝ))) := by
    refine Eventually.of_forall (fun N => ?_)
    have hm : Measurable (trapStepSum N (d N)) := by
      unfold trapStepSum
      exact Finset.measurable_sum _ (fun _ _ => measurable_const.indicator measurableSet_Ico)
    exact hm.aestronglyMeasurable
  have hF_bound : ∀ᶠ N in atTop, ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖trapStepSum N (d N) u‖ ≤ bound u := by
    filter_upwards [eventually_ge_atTop 1, hd_le] with N hN hdN
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    rw [trapStepSum_eval hN hu0.le]
    split_ifs with hlt
    · set m := Nat.floor (u * Real.sqrt (N : ℝ))
      rw [Real.norm_of_nonneg (qProd_nonneg N (d N) (m + 1))]
      by_cases hu1 : u < 1
      · calc qProd N (d N) (m + 1) ≤ 1 := qProd_le_one hN
          _ = Real.exp (1 / 8) * Real.exp (-(1 / 8)) := by rw [← Real.exp_add]; simp
          _ ≤ Real.exp (1 / 8) * Real.exp (-(1 / 8) * u ^ 2) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
              nlinarith
      · have hu1 : 1 ≤ u := not_lt.mp hu1
        have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
          have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
        have hprod_ge1 : 1 ≤ u * Real.sqrt (N : ℝ) := by nlinarith
        have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
          intro hm0
          have := Nat.lt_floor_add_one (u * Real.sqrt (N : ℝ))
          rw [show Nat.floor (u * Real.sqrt (N : ℝ)) = 0 from hm0] at this
          simp at this
          linarith)
        have hm_half : u * Real.sqrt (N : ℝ) / 2 ≤ (m : ℝ) := by
          have h1 : u * Real.sqrt (N : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          linarith
        have htri : u ^ 2 * (N : ℝ) / 4 ≤ ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) := by
          have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
          have hcast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
          rw [hcast]
          have hm_sq : (u * Real.sqrt (N : ℝ) / 2) ^ 2 ≤ (m : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hm_half 2
          have hrew : (u * Real.sqrt (N : ℝ) / 2) ^ 2 = u ^ 2 * (N : ℝ) / 4 := by
            rw [div_pow, mul_pow, hsq]; ring
          rw [hrew] at hm_sq
          push_cast
          nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
        have hq := qProd_le_exp_tri (N := N) (d := d N) (k := m + 1) hN (by omega) (by omega)
        have hexp_le : Real.exp (-(((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1)) / (2 * (N : ℝ))) ≤
            Real.exp (-(1 / 8) * u ^ 2) := by
          apply Real.exp_le_exp.mpr
          have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
          rw [div_le_iff₀ (by positivity)]
          linarith
        have h1le : (1 : ℝ) ≤ Real.exp (1 / 8) := by linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
        calc qProd N (d N) (m + 1)
            ≤ Real.exp (-(1 / 8) * u ^ 2) := le_trans hq hexp_le
          _ = 1 * Real.exp (-(1 / 8) * u ^ 2) := (one_mul _).symm
          _ ≤ Real.exp (1 / 8) * Real.exp (-(1 / 8) * u ^ 2) :=
              mul_le_mul_of_nonneg_right h1le (Real.exp_nonneg _)
    · rw [norm_zero]
      exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hF_lim : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun N : ℕ => trapStepSum N (d N) u) atTop (nhds (Real.exp (-c * u - u ^ 2 / 2))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    let mN : ℕ → ℕ := fun N => Nat.floor (u * Real.sqrt (N : ℝ))
    have hm_div : Tendsto (fun N : ℕ => (mN N : ℝ) / Real.sqrt (N : ℝ)) atTop (nhds u) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (show Tendsto (fun N : ℕ => u - (Real.sqrt (N : ℝ))⁻¹) atTop (nhds u) by
          simpa using tendsto_const_nhds.sub hinv_sqrt_0)
        tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with N hN
        have hsp : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have hlt := Nat.lt_floor_add_one (u * Real.sqrt (N : ℝ))
        have h1 : u * Real.sqrt (N : ℝ) - 1 ≤ (mN N : ℝ) := by linarith
        calc u - (Real.sqrt (N : ℝ))⁻¹ = (u * Real.sqrt (N : ℝ) - 1) / Real.sqrt (N : ℝ) := by
              field_simp [hsp.ne']
          _ ≤ (mN N : ℝ) / Real.sqrt (N : ℝ) := div_le_div_of_nonneg_right h1 hsp.le
      · filter_upwards [eventually_ge_atTop 1] with N hN
        have hsp : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by positivity)
        exact (div_le_iff₀ hsp).mpr (Nat.floor_le (by positivity))
    have hm1_div : Tendsto (fun N : ℕ => ((mN N : ℝ) + 1) / Real.sqrt (N : ℝ)) atTop (nhds u) := by
      have h := hm_div.add hinv_sqrt_0
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N _
      ring
    -- Eventually `mN N < N - d N` and `(d N + mN N) / N ≤ 1 / 2`.
    have hdm_div_N : Tendsto (fun N : ℕ => ((d N : ℝ) + (mN N : ℝ)) / (N : ℝ)) atTop (nhds 0) := by
      have hmul : Tendsto (fun N : ℕ =>
          ((d N : ℝ) / Real.sqrt (N : ℝ) + (mN N : ℝ) / Real.sqrt (N : ℝ)) * (Real.sqrt (N : ℝ))⁻¹)
          atTop (nhds ((c + u) * 0)) := (hd_lim.add hm_div).mul hinv_sqrt_0
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
      have hs0 : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
      field_simp [hNpos.ne', hs0]
      nlinarith
    have hev_half : ∀ᶠ N in atTop, ((d N : ℝ) + (mN N : ℝ)) / (N : ℝ) ≤ 1 / 2 :=
      hdm_div_N.eventually (Iic_mem_nhds (by norm_num))
    -- Main sum S1 → c * u + u^2 / 2 and error E → 0.
    let S1 : ℕ → ℝ := fun N =>
      ((mN N : ℝ) / Real.sqrt (N : ℝ)) * ((d N : ℝ) / Real.sqrt (N : ℝ)) +
        (1 / 2) * ((mN N : ℝ) / Real.sqrt (N : ℝ)) * (((mN N : ℝ) + 1) / Real.sqrt (N : ℝ))
    let E2 : ℕ → ℝ := fun N =>
      (mN N : ℝ) * (((d N : ℝ) + (mN N : ℝ)) / (N : ℝ)) ^ 2
    have hS1_lim : Tendsto S1 atTop (nhds (c * u + u ^ 2 / 2)) := by
      have h := (hm_div.mul hd_lim).add ((tendsto_const_nhds (x := (1 / 2 : ℝ)).mul hm_div).mul hm1_div)
      convert h using 2
      ring
    have hE2_lim : Tendsto E2 atTop (nhds 0) := by
      have hmul : Tendsto (fun N : ℕ =>
          ((mN N : ℝ) / Real.sqrt (N : ℝ)) *
          (((d N : ℝ) / Real.sqrt (N : ℝ) + (mN N : ℝ) / Real.sqrt (N : ℝ)) ^ 2 *
            (Real.sqrt (N : ℝ))⁻¹)) atTop (nhds (u * ((c + u) ^ 2 * 0))) :=
        hm_div.mul (((hd_lim.add hm_div).pow 2).mul hinv_sqrt_0)
      rw [mul_zero, mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
      have hsq4 : Real.sqrt (N : ℝ) ^ 4 = (N : ℝ) ^ 2 := by
        calc Real.sqrt (N : ℝ) ^ 4 = (Real.sqrt (N : ℝ) ^ 2) ^ 2 := by ring
          _ = (N : ℝ) ^ 2 := by rw [hsq]
      have hs0 : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
      simp only [E2]
      field_simp [hNpos.ne', hs0]
      rw [hsq4]
      ring
    have hlog_lim : Tendsto (fun N : ℕ => ∑ j ∈ Finset.Icc 1 (mN N),
        Real.log (1 - ((d N : ℝ) + (j : ℝ)) / (N : ℝ))) atTop (nhds (-c * u - u ^ 2 / 2)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (show Tendsto (fun N => -S1 N - E2 N) atTop (nhds (-c * u - u ^ 2 / 2)) by
          have := hS1_lim.neg.sub hE2_lim
          convert this using 2; ring)
        (show Tendsto (fun N => -S1 N) atTop (nhds (-c * u - u ^ 2 / 2)) by
          have := hS1_lim.neg
          convert this using 2; ring) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1, hev_half] with N hN hhalf
        have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
        have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
        have hsum_j : ∑ j ∈ Finset.Icc 1 (mN N), (((d N : ℝ) + (j : ℝ)) / (N : ℝ)) = S1 N := by
          simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
            nsmul_eq_mul, ← Finset.sum_div, sum_Icc_nat_cast]
          have hc_Icc : mN N + 1 - 1 = mN N := by omega
          rw [hc_Icc]
          simp only [S1]
          have hs0 : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
          field_simp [hNpos.ne', hs0]
          nlinarith
        have hsum_sq : ∑ j ∈ Finset.Icc 1 (mN N), ((((d N : ℝ) + (j : ℝ)) / (N : ℝ)) ^ 2) ≤ E2 N := by
          calc ∑ j ∈ Finset.Icc 1 (mN N), ((((d N : ℝ) + (j : ℝ)) / (N : ℝ)) ^ 2)
              ≤ ∑ _j ∈ Finset.Icc 1 (mN N), ((((d N : ℝ) + (mN N : ℝ)) / (N : ℝ)) ^ 2) := by
                refine Finset.sum_le_sum (fun j hj => ?_)
                have hjle : (j : ℝ) ≤ (mN N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
                exact pow_le_pow_left₀ (by positivity)
                  (div_le_div_of_nonneg_right (by linarith) hNpos.le) 2
            _ = E2 N := by
                rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
                have hc_Icc : mN N + 1 - 1 = mN N := by omega
                rw [hc_Icc]
        have hterm_ge : ∑ j ∈ Finset.Icc 1 (mN N),
            (-(((d N : ℝ) + (j : ℝ)) / (N : ℝ)) - (((d N : ℝ) + (j : ℝ)) / (N : ℝ)) ^ 2) ≤
            ∑ j ∈ Finset.Icc 1 (mN N), Real.log (1 - ((d N : ℝ) + (j : ℝ)) / (N : ℝ)) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hjle : (j : ℝ) ≤ (mN N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
          have hxle : ((d N : ℝ) + (j : ℝ)) / (N : ℝ) ≤ 1 / 2 :=
            le_trans (div_le_div_of_nonneg_right (by linarith) hNpos.le) hhalf
          exact log_one_sub_ge (by positivity) hxle
        rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, hsum_j] at hterm_ge
        linarith
      · filter_upwards [eventually_ge_atTop 1, hev_half] with N hN hhalf
        have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
        have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
        have hsum_j : ∑ j ∈ Finset.Icc 1 (mN N), (((d N : ℝ) + (j : ℝ)) / (N : ℝ)) = S1 N := by
          simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
            nsmul_eq_mul, ← Finset.sum_div, sum_Icc_nat_cast]
          have hc_Icc : mN N + 1 - 1 = mN N := by omega
          rw [hc_Icc]
          simp only [S1]
          have hs0 : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
          field_simp [hNpos.ne', hs0]
          nlinarith
        have hterm_le : ∑ j ∈ Finset.Icc 1 (mN N),
            Real.log (1 - ((d N : ℝ) + (j : ℝ)) / (N : ℝ)) ≤
            ∑ j ∈ Finset.Icc 1 (mN N), (-(((d N : ℝ) + (j : ℝ)) / (N : ℝ))) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hjle : (j : ℝ) ≤ (mN N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
          have hxle : ((d N : ℝ) + (j : ℝ)) / (N : ℝ) ≤ 1 / 2 :=
            le_trans (div_le_div_of_nonneg_right (by linarith) hNpos.le) hhalf
          have hpos : 0 < 1 - ((d N : ℝ) + (j : ℝ)) / (N : ℝ) := by linarith
          have := Real.log_le_sub_one_of_pos hpos
          linarith
        rw [Finset.sum_neg_distrib, hsum_j] at hterm_le
        exact hterm_le
    have hexp_lim := (Real.continuous_exp.tendsto _).comp hlog_lim
    refine hexp_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hd_le, hev_half] with N hN hdN hhalf
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hm_lt : mN N < N - d N := by
      have hdm : (d N : ℝ) + (mN N : ℝ) < (N : ℝ) := by
        have h1 : (d N : ℝ) + (mN N : ℝ) ≤ (N : ℝ) / 2 := by
          have := (div_le_iff₀ hNpos).mp hhalf
          linarith
        linarith
      have : d N + mN N < N := by exact_mod_cast hdm
      omega
    rw [trapStepSum_eval hN hu0.le]
    have hm_lt' : Nat.floor (u * Real.sqrt (N : ℝ)) < N - d N := hm_lt
    simp only [hm_lt', ↓reduceIte]
    change Real.exp (∑ j ∈ Finset.Icc 1 (mN N),
        Real.log (1 - ((d N : ℝ) + (j : ℝ)) / (N : ℝ))) = qProd N (d N) (mN N + 1)
    unfold qProd
    have hsub1 : mN N + 1 - 1 = mN N := by omega
    rw [hsub1, Real.exp_sum]
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hjle : j ≤ mN N := (Finset.mem_Icc.mp hj).2
    have hdj : d N + j ≤ N := by omega
    have hxle : ((d N : ℝ) + (j : ℝ)) / (N : ℝ) ≤ 1 / 2 :=
      le_trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left hjle (d N)) hNpos.le) hhalf
    rw [Real.exp_log (by linarith)]
    have hsub : ((N - d N - j : ℕ) : ℝ) = (N : ℝ) - (d N : ℝ) - (j : ℝ) := by
      have : N - d N - j = N - (d N + j) := by omega
      rw [this, Nat.cast_sub hdj, Nat.cast_add]; ring
    rw [hsub]
    field_simp [hNpos.ne']
    ring
  have hDCT : Tendsto (fun N : ℕ => ∫ u in Ioi (0 : ℝ), trapStepSum N (d N) u) atTop
      (nhds (∫ u in Ioi (0 : ℝ), Real.exp (-c * u - u ^ 2 / 2))) :=
    tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound hbound_int hF_lim
  -- Step 2: Assemble `pTrapFormula N (d N) = (1 - (d N / N)^2) * (1 - (d N / √N) * ∫ trapStepSum)`.
  have hcomb : Tendsto (fun N : ℕ =>
      (1 - ((d N : ℝ) / (N : ℝ)) ^ 2) *
        (1 - ((d N : ℝ) / Real.sqrt (N : ℝ)) * ∫ u in Ioi (0 : ℝ), trapStepSum N (d N) u))
      atTop (nhds ((1 - (0 : ℝ) ^ 2) * (1 - c * ∫ u in Ioi (0 : ℝ), Real.exp (-c * u - u ^ 2 / 2)))) :=
    (tendsto_const_nhds.sub (hd_div_N_0.pow 2)).mul (tendsto_const_nhds.sub (hd_lim.mul hDCT))
  rw [integral_u_mul_exp_eq hc]
  have hlim_simp : (1 - (0 : ℝ) ^ 2) * (1 - c * ∫ u in Ioi (0 : ℝ), Real.exp (-c * u - u ^ 2 / 2)) =
      1 - c * ∫ u in Ioi (0 : ℝ), Real.exp (-c * u - u ^ 2 / 2) := by ring
  rw [hlim_simp] at hcomb
  refine hcomb.congr' ?_
  have hev_lt : ∀ᶠ N in atTop, d N < N := by
    have hhalf : ∀ᶠ N in atTop, (d N : ℝ) / (N : ℝ) < 1 :=
      hd_div_N_0.eventually (Iio_mem_nhds zero_lt_one)
    filter_upwards [eventually_ge_atTop 1, hhalf] with N hN hlt
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have : (d N : ℝ) < (N : ℝ) := by rwa [div_lt_one hNpos] at hlt
    exact_mod_cast this
  filter_upwards [eventually_ge_atTop 1, hd_le, hev_lt] with N hN hdN hlt
  rw [pTrapFormula_eq_one_sub_sq_mul_pTrapA hN hdN, integral_trapStepSum hN]
  have h1sub := one_sub_pTrapA_eq hlt
  have hpA : pTrapA N (d N) = 1 - ((d N : ℝ) / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 (N - d N), qProd N (d N) k := by
    linarith
  rw [hpA]
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
  have hs0 : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
  congr 1
  have hfrac : ((d N : ℝ) / Real.sqrt (N : ℝ)) * ((1 / Real.sqrt (N : ℝ)) *
      ∑ k ∈ Finset.Icc 1 (N - d N), qProd N (d N) k) =
      ((d N : ℝ) / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 (N - d N), qProd N (d N) k := by
    have hsq2 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
    field_simp [hNpos.ne', hs0]
    rw [hsq2]
    ring
  rw [hfrac]

end
end VowParallelCollision
