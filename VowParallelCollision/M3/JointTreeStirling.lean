/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import VowParallelCollision.Defs
public import VowParallelCollision.M3.AlgebraicOptima
public import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stirling Factorization and Entropy Bounds for `jointTreeProb`

Shared analytic engine for both Theorem 5(i) (finite-`N` lower bound on the `W × W` window)
and Theorem 6(ii) (global main-region envelope and tail decay of `sfpFiniteYield`):
- Exact factorization `jointTreeProb N d k₁ k₂ = borelWeight k₁ * borelWeight k₂ * tailKernel N d (k₁ + k₂)`.
- Exact Stirling bounds on `borelWeight` and `tailKernel` via Mathlib's `Stirling.stirlingSeq`.
- Elementary two-sided bounds on the entropy function `sfpEntropy θ u = (1 - θ - u) log((1 - u)/(1 - θ - u))`.
- Window lower bound `∑_{W × W} jointTreeProb ≥ (1 / 128) (d / N)^2`.
- Main-region upper bound on `k₁ + k₂ ≤ M / 2` and exponentially decaying tail bound on `k₁ + k₂ > M / 2`.
-/

@[expose] public section

namespace VowParallelCollision

open scoped BigOperators Classical
noncomputable section

/-! ### Stirling identities for `borelWeight` and `tailKernel` -/

def borelWeight (k : ℕ) : ℝ :=
  Real.exp (-(k : ℝ)) * (k : ℝ) ^ (k - 1) / (k.factorial : ℝ)

def tailKernel (N d s : ℕ) : ℝ :=
  let M := N - d
  Real.exp (s : ℝ) * (((M - 2).factorial : ℝ) / ((M - s).factorial : ℝ)) *
    ((N - s : ℕ) : ℝ) ^ (M - s) / (N : ℝ) ^ (M - 2)

def sfpEntropy (θ u : ℝ) : ℝ :=
  if u < 1 - θ then (1 - θ - u) * Real.log ((1 - u) / (1 - θ - u)) else 0

lemma stirlingSeq_le_exp_div_sqrt_two {n : ℕ} (hn : 1 ≤ n) :
    Stirling.stirlingSeq n ≤ Real.exp 1 / Real.sqrt 2 := by
  have h1 : n = (n - 1) + 1 := by omega
  rw [h1]
  have hanti := Stirling.stirlingSeq'_antitone (Nat.zero_le (n - 1))
  simpa [Function.comp_apply, Stirling.stirlingSeq_one] using hanti

lemma factorial_eq_stirling {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) =
      Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n * Stirling.stirlingSeq n := by
  unfold Stirling.stirlingSeq
  have hden : Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
  field_simp [hden]

lemma borelWeight_eq_stirling {k : ℕ} (hk : 1 ≤ k) :
    borelWeight k =
      1 / (Real.sqrt 2 * Stirling.stirlingSeq k * ((k : ℝ) * Real.sqrt (k : ℝ))) := by
  unfold borelWeight
  rw [factorial_eq_stirling hk]
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hstpos : 0 < Stirling.stirlingSeq k := by
    have h1 : k = (k - 1) + 1 := by omega
    rw [h1]; exact Stirling.stirlingSeq'_pos (k - 1)
  have hexp_pow : (Real.exp 1) ^ k = Real.exp (k : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one]
  have hk_pow : (k : ℝ) ^ k = (k : ℝ) * (k : ℝ) ^ (k - 1) := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  rw [div_pow, hexp_pow, hk_pow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.exp_neg]
  have hne1 : Real.exp (k : ℝ) ≠ 0 := (Real.exp_pos _).ne'
  have hne2 : (k : ℝ) ^ (k - 1) ≠ 0 := by positivity
  have hne3 : Real.sqrt (k : ℝ) ≠ 0 := by positivity
  have hne4 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne1, hne2, hne3, hne4, hkpos.ne', hstpos.ne']

lemma borelWeight_nonneg (k : ℕ) : 0 ≤ borelWeight k := by
  unfold borelWeight; positivity

lemma borelWeight_le {k : ℕ} (hk : 1 ≤ k) :
    borelWeight k ≤ 1 / (Real.sqrt (2 * Real.pi) * ((k : ℝ) * Real.sqrt (k : ℝ))) := by
  rw [borelWeight_eq_stirling hk]
  have hpi : Real.sqrt Real.pi ≤ Stirling.stirlingSeq k :=
    Stirling.sqrt_pi_le_stirlingSeq (by omega)
  have hstpos : 0 < Stirling.stirlingSeq k := by
    have h1 : k = (k - 1) + 1 := by omega
    rw [h1]; exact Stirling.stirlingSeq'_pos (k - 1)
  have hmul : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) _
  rw [hmul, one_div_le_one_div (by positivity) (by positivity)]
  gcongr

lemma borelWeight_ge {k : ℕ} (hk : 1 ≤ k) :
    1 / (Real.exp 1 * ((k : ℝ) * Real.sqrt (k : ℝ))) ≤ borelWeight k := by
  rw [borelWeight_eq_stirling hk]
  have hstpos : 0 < Stirling.stirlingSeq k := by
    have h1 : k = (k - 1) + 1 := by omega
    rw [h1]; exact Stirling.stirlingSeq'_pos (k - 1)
  have hle := stirlingSeq_le_exp_div_sqrt_two hk
  rw [one_div_le_one_div (by positivity) (by positivity)]
  have h2 : Real.sqrt 2 * Stirling.stirlingSeq k ≤ Real.exp 1 := by
    have h := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg 2)
    have hsqrt2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hsqrt2] at h
    exact h
  gcongr

lemma jointTreeProb_factored_eq {N d k₁ k₂ : ℕ} (hdN : d + 2 ≤ N)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk12 : k₁ + k₂ ≤ N - d) :
    jointTreeProb N d k₁ k₂ =
      borelWeight k₁ * borelWeight k₂ * tailKernel N d (k₁ + k₂) := by
  unfold jointTreeProb borelWeight tailKernel
  dsimp only
  set M := N - d
  have hN1 : 1 ≤ N := by omega
  have hM2 : 2 ≤ M := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hchoose1 :
      (((M - 2).choose (k₁ - 1) : ℕ) : ℝ) * (((k₁ - 1).factorial : ℕ) : ℝ) *
        (((M - 1 - k₁).factorial : ℕ) : ℝ) = (((M - 2).factorial : ℕ) : ℝ) := by
    have hsub : (M - 2) - (k₁ - 1) = M - 1 - k₁ := by omega
    have hnat := Nat.choose_mul_factorial_mul_factorial (show k₁ - 1 ≤ M - 2 by omega)
    rw [hsub] at hnat
    exact_mod_cast hnat
  have hchoose2 :
      (((M - 1 - k₁).choose (k₂ - 1) : ℕ) : ℝ) * (((k₂ - 1).factorial : ℕ) : ℝ) *
        (((M - (k₁ + k₂)).factorial : ℕ) : ℝ) = (((M - 1 - k₁).factorial : ℕ) : ℝ) := by
    have hsub : (M - 1 - k₁) - (k₂ - 1) = M - (k₁ + k₂) := by omega
    have hnat := Nat.choose_mul_factorial_mul_factorial (show k₂ - 1 ≤ M - 1 - k₁ by omega)
    rw [hsub] at hnat
    exact_mod_cast hnat
  have hfac1 : (k₁.factorial : ℝ) = (k₁ : ℝ) * ((k₁ - 1).factorial : ℝ) := by
    have h := Nat.mul_factorial_pred (show k₁ ≠ 0 by omega)
    exact_mod_cast h.symm
  have hfac2 : (k₂.factorial : ℝ) = (k₂ : ℝ) * ((k₂ - 1).factorial : ℝ) := by
    have h := Nat.mul_factorial_pred (show k₂ ≠ 0 by omega)
    exact_mod_cast h.symm
  have hpow1 : ((k₁ : ℝ) ^ (k₁ - 2)) * (k₁ : ℝ) = (k₁ : ℝ) ^ (k₁ - 1) := by
    by_cases h1 : k₁ = 1
    · subst h1; simp
    · rw [← pow_succ]; congr 1; omega
  have hpow2 : ((k₂ : ℝ) ^ (k₂ - 2)) * (k₂ : ℝ) = (k₂ : ℝ) ^ (k₂ - 1) := by
    by_cases h2 : k₂ = 1
    · subst h2; simp
    · rw [← pow_succ]; congr 1; omega
  have hexp_cancel : Real.exp (-(k₁ : ℝ)) * Real.exp (-(k₂ : ℝ)) * Real.exp ((k₁ + k₂ : ℕ) : ℝ) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    push_cast
    have h0 : -(k₁ : ℝ) + -(k₂ : ℝ) + ((k₁ : ℝ) + (k₂ : ℝ)) = 0 := by ring
    rw [h0, Real.exp_zero]
  have hsub_eq1 : N - k₁ - k₂ = N - (k₁ + k₂) := by omega
  have hsub_eq2 : M - k₁ - k₂ = M - (k₁ + k₂) := by omega
  rw [hsub_eq1, hsub_eq2]
  push_cast
  have hfac1_ne : ((k₁ - 1).factorial : ℝ) ≠ 0 := by positivity
  have hfac2_ne : ((k₂ - 1).factorial : ℝ) ≠ 0 := by positivity
  have hfacMs_ne : ((M - (k₁ + k₂)).factorial : ℝ) ≠ 0 := by positivity
  have hfacM1_ne : ((M - 1 - k₁).factorial : ℝ) ≠ 0 := by positivity
  have hk1_ne : (k₁ : ℝ) ≠ 0 := by positivity
  have hk2_ne : (k₂ : ℝ) ≠ 0 := by positivity
  have hNpow_ne : (N : ℝ) ^ (M - 2) ≠ 0 := by positivity
  have hcomb_eq :
      (((M - 2).choose (k₁ - 1) : ℕ) : ℝ) * (((M - 1 - k₁).choose (k₂ - 1) : ℕ) : ℝ) =
        (((M - 2).factorial : ℕ) : ℝ) /
          ((((k₁ - 1).factorial : ℕ) : ℝ) * (((k₂ - 1).factorial : ℕ) : ℝ) *
            (((M - (k₁ + k₂)).factorial : ℕ) : ℝ)) := by
    have hprod :
        (((M - 2).choose (k₁ - 1) : ℕ) : ℝ) * (((M - 1 - k₁).choose (k₂ - 1) : ℕ) : ℝ) *
          ((((k₁ - 1).factorial : ℕ) : ℝ) * (((k₂ - 1).factorial : ℕ) : ℝ) *
            (((M - (k₁ + k₂)).factorial : ℕ) : ℝ)) = (((M - 2).factorial : ℕ) : ℝ) := by
      calc _ = (((M - 2).choose (k₁ - 1) : ℕ) : ℝ) * (((k₁ - 1).factorial : ℕ) : ℝ) *
              ((((M - 1 - k₁).choose (k₂ - 1) : ℕ) : ℝ) * (((k₂ - 1).factorial : ℕ) : ℝ) *
                (((M - (k₁ + k₂)).factorial : ℕ) : ℝ)) := by ring
        _ = (((M - 2).choose (k₁ - 1) : ℕ) : ℝ) * (((k₁ - 1).factorial : ℕ) : ℝ) *
              (((M - 1 - k₁).factorial : ℕ) : ℝ) := by rw [hchoose2]
        _ = (((M - 2).factorial : ℕ) : ℝ) := hchoose1
    rw [eq_div_iff (by positivity)]
    exact hprod
  rw [hcomb_eq, hfac1, hfac2]
  have hpow1' : (k₁ : ℝ) ^ (k₁ - 1) / ((k₁ : ℝ) * ((k₁ - 1).factorial : ℝ)) =
      (k₁ : ℝ) ^ (k₁ - 2) / ((k₁ - 1).factorial : ℝ) := by
    rw [← hpow1]; field_simp [hk1_ne, hfac1_ne]
  have hpow2' : (k₂ : ℝ) ^ (k₂ - 1) / ((k₂ : ℝ) * ((k₂ - 1).factorial : ℝ)) =
      (k₂ : ℝ) ^ (k₂ - 2) / ((k₂ - 1).factorial : ℝ) := by
    rw [← hpow2]; field_simp [hk2_ne, hfac2_ne]
  have hexp_split : Real.exp ((k₁ : ℝ) + (k₂ : ℝ)) = Real.exp ((k₁ + k₂ : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hexp_split]
  calc (((M - 2).factorial : ℕ) : ℝ) /
          ((((k₁ - 1).factorial : ℕ) : ℝ) * (((k₂ - 1).factorial : ℕ) : ℝ) *
            (((M - (k₁ + k₂)).factorial : ℕ) : ℝ)) *
        (k₁ : ℝ) ^ (k₁ - 2) * (k₂ : ℝ) ^ (k₂ - 2) * ((N - (k₁ + k₂) : ℕ) : ℝ) ^ (M - (k₁ + k₂)) /
        (N : ℝ) ^ (M - 2)
      = (Real.exp (-(k₁ : ℝ)) * Real.exp (-(k₂ : ℝ)) * Real.exp ((k₁ + k₂ : ℕ) : ℝ)) *
        (((k₁ : ℝ) ^ (k₁ - 2) / ((k₁ - 1).factorial : ℝ)) *
         ((k₂ : ℝ) ^ (k₂ - 2) / ((k₂ - 1).factorial : ℝ)) *
         ((((M - 2).factorial : ℕ) : ℝ) / (((M - (k₁ + k₂)).factorial : ℕ) : ℝ) *
          ((N - (k₁ + k₂) : ℕ) : ℝ) ^ (M - (k₁ + k₂)) / (N : ℝ) ^ (M - 2))) := by
        rw [hexp_cancel, one_mul]; ring
    _ = _ := by
        rw [← hpow1', ← hpow2']
        ring

/-- Exact entropy expression for `tailKernel N d s` when `M - s ≥ 1`. -/
lemma tailKernel_eq_stirling_entropy {N d s : ℕ} (hd1 : 1 ≤ d) (hdN : d + 2 ≤ N)
    (hs2 : 2 ≤ s) (hsM : s < N - d) :
    let M := N - d
    let m := M - s
    let θ : ℝ := (d : ℝ) / (N : ℝ)
    tailKernel N d s =
      ((N : ℝ) ^ 2 / ((M : ℝ) * ((M - 1 : ℕ) : ℝ))) *
      (Stirling.stirlingSeq M / Stirling.stirlingSeq m) *
      Real.sqrt ((M : ℝ) / (m : ℝ)) *
      Real.exp ((N : ℝ) * (sfpEntropy θ ((s : ℝ) / (N : ℝ)) - sfpEntropy θ 0)) := by
  intro M m θ
  have hN1 : 1 ≤ N := by omega
  have hM2 : 2 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hm1 : 1 ≤ m := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hNs_pos : (0 : ℝ) < ((N - s : ℕ) : ℝ) := by
    have : 1 ≤ N - s := by omega
    positivity
  have hθ_lt1 : θ < 1 := by
    dsimp only [θ]; rw [div_lt_one hNpos]; exact_mod_cast (show d < N by omega)
  have h1mθ : 1 - θ = (M : ℝ) / (N : ℝ) := by
    dsimp only [θ, M]; rw [Nat.cast_sub (by omega)]; field_simp [hNpos.ne']
  have h1mu : 1 - (s : ℝ) / (N : ℝ) = ((N - s : ℕ) : ℝ) / (N : ℝ) := by
    rw [Nat.cast_sub (by omega)]; field_simp [hNpos.ne']
  have h1mθu : 1 - θ - (s : ℝ) / (N : ℝ) = (m : ℝ) / (N : ℝ) := by
    rw [h1mθ]
    have hM_eq : (M : ℝ) - (s : ℝ) = (m : ℝ) := by
      have : M = m + s := by omega
      have h : (M : ℝ) = (m : ℝ) + (s : ℝ) := by exact_mod_cast this
      linarith
    rw [← sub_div, hM_eq]
  have hu_lt : (s : ℝ) / (N : ℝ) < 1 - θ := by
    rw [h1mθ, div_lt_div_iff_of_pos_right hNpos]; exact_mod_cast hsM
  have h0_lt : (0 : ℝ) < 1 - θ := by linarith
  have hs_ent : sfpEntropy θ ((s : ℝ) / (N : ℝ)) =
      ((m : ℝ) / (N : ℝ)) * Real.log (((N - s : ℕ) : ℝ) / (m : ℝ)) := by
    unfold sfpEntropy
    rw [ite_eq_left_iff.mpr (fun h => absurd hu_lt h), h1mu, h1mθu]
    congr 2
    field_simp [hNpos.ne', hmpos.ne']
  have h0_ent : sfpEntropy θ 0 = ((M : ℝ) / (N : ℝ)) * Real.log ((N : ℝ) / (M : ℝ)) := by
    unfold sfpEntropy
    rw [ite_eq_left_iff.mpr (fun h => absurd h0_lt h), sub_zero, sub_zero, h1mθ]
    congr 2
    field_simp [hNpos.ne', hMpos.ne']
  have hent_diff :
      Real.exp ((N : ℝ) * (sfpEntropy θ ((s : ℝ) / (N : ℝ)) - sfpEntropy θ 0)) =
        ((M : ℝ) ^ M / (m : ℝ) ^ m) * ((N - s : ℕ) : ℝ) ^ m / (N : ℝ) ^ M := by
    rw [hs_ent, h0_ent, Real.log_div hNs_pos.ne' hmpos.ne', Real.log_div hNpos.ne' hMpos.ne']
    have hmul : (N : ℝ) * ((m : ℝ) / (N : ℝ) * (Real.log ((N - s : ℕ) : ℝ) - Real.log (m : ℝ)) -
        (M : ℝ) / (N : ℝ) * (Real.log (N : ℝ) - Real.log (M : ℝ))) =
        ((M : ℝ) * Real.log (M : ℝ) - (m : ℝ) * Real.log (m : ℝ)) +
        ((m : ℝ) * Real.log ((N - s : ℕ) : ℝ) - (M : ℝ) * Real.log (N : ℝ)) := by
      field_simp [hNpos.ne']; ring
    rw [hmul, Real.exp_add, Real.exp_sub, Real.exp_sub]
    have he1 : Real.exp ((M : ℝ) * Real.log (M : ℝ)) = (M : ℝ) ^ M := by
      rw [mul_comm, ← Real.rpow_def_of_pos hMpos, Real.rpow_natCast]
    have he2 : Real.exp ((m : ℝ) * Real.log (m : ℝ)) = (m : ℝ) ^ m := by
      rw [mul_comm, ← Real.rpow_def_of_pos hmpos, Real.rpow_natCast]
    have he3 : Real.exp ((m : ℝ) * Real.log ((N - s : ℕ) : ℝ)) = ((N - s : ℕ) : ℝ) ^ m := by
      rw [mul_comm, ← Real.rpow_def_of_pos hNs_pos, Real.rpow_natCast]
    have he4 : Real.exp ((M : ℝ) * Real.log (N : ℝ)) = (N : ℝ) ^ M := by
      rw [mul_comm, ← Real.rpow_def_of_pos hNpos, Real.rpow_natCast]
    rw [he1, he2, he3, he4]
    ring
  rw [hent_diff]
  unfold tailKernel
  change Real.exp (s : ℝ) * (((M - 2).factorial : ℝ) / (m.factorial : ℝ)) *
      ((N - s : ℕ) : ℝ) ^ m / (N : ℝ) ^ (M - 2) = _
  have hMfac : (M.factorial : ℝ) = (M : ℝ) * ((M - 1 : ℕ) : ℝ) * ((M - 2).factorial : ℝ) := by
    have h1 : M.factorial = M * (M - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
    have h2 : (M - 1).factorial = (M - 1) * (M - 2).factorial := by
      have := (Nat.mul_factorial_pred (show M - 1 ≠ 0 by omega)).symm
      simpa [show M - 1 - 1 = M - 2 by omega] using this
    rw [h1, h2]; push_cast; ring
  have hM2fac : ((M - 2).factorial : ℝ) = (M.factorial : ℝ) / ((M : ℝ) * ((M - 1 : ℕ) : ℝ)) := by
    have hden : (M : ℝ) * ((M - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 1 ≤ M - 1 := by omega
      positivity
    rw [eq_div_iff hden, mul_comm, hMfac]
  rw [hM2fac, factorial_eq_stirling hM1, factorial_eq_stirling hm1]
  have hstM_ne : Stirling.stirlingSeq M ≠ 0 := by
    have h1 : M = (M - 1) + 1 := by omega
    rw [h1]; exact (Stirling.stirlingSeq'_pos (M - 1)).ne'
  have hstm_ne : Stirling.stirlingSeq m ≠ 0 := by
    have h1 : m = (m - 1) + 1 := by omega
    rw [h1]; exact (Stirling.stirlingSeq'_pos (m - 1)).ne'
  have hexpM : (Real.exp 1) ^ M = Real.exp (M : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have hexpm : (Real.exp 1) ^ m = Real.exp (m : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have hexp_s : Real.exp (M : ℝ) = Real.exp (s : ℝ) * Real.exp (m : ℝ) := by
    rw [← Real.exp_add]; congr 1
    exact_mod_cast (show M = s + m by omega)
  have hN_pow : (N : ℝ) ^ M = (N : ℝ) ^ 2 * (N : ℝ) ^ (M - 2) := by
    rw [← pow_add]; congr 1; omega
  rw [div_pow, div_pow, hexpM, hexpm, hexp_s, hN_pow,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_div hMpos.le]
  have hM1_ne : ((M - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 1 ≤ M - 1 := by omega
    positivity
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsqrtM_ne : Real.sqrt (M : ℝ) ≠ 0 := by positivity
  have hsqrtm_ne : Real.sqrt (m : ℝ) ≠ 0 := by positivity
  have hexp_s_ne : Real.exp (s : ℝ) ≠ 0 := (Real.exp_pos _).ne'
  have hexp_m_ne : Real.exp (m : ℝ) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hNpos.ne', hMpos.ne', hmpos.ne', hM1_ne, hstM_ne, hstm_ne,
    hsqrt2_ne, hsqrtM_ne, hsqrtm_ne, hexp_s_ne, hexp_m_ne]

/-- Exact entropy expression for `tailKernel N d M` at the boundary `s = M = N - d`. -/
lemma tailKernel_eq_stirling_boundary {N d : ℕ} (hd1 : 1 ≤ d) (hdN : d + 2 ≤ N) :
    let M := N - d
    let θ : ℝ := (d : ℝ) / (N : ℝ)
    tailKernel N d M =
      ((N : ℝ) ^ 2 / ((M : ℝ) * ((M - 1 : ℕ) : ℝ))) *
      (Real.sqrt 2 * Stirling.stirlingSeq M) *
      Real.sqrt (M : ℝ) *
      Real.exp ((N : ℝ) * (sfpEntropy θ ((M : ℝ) / (N : ℝ)) - sfpEntropy θ 0)) := by
  intro M θ
  have hN1 : 1 ≤ N := by omega
  have hM2 : 2 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have h1mθ : 1 - θ = (M : ℝ) / (N : ℝ) := by
    dsimp only [θ, M]; rw [Nat.cast_sub (by omega)]; field_simp [hNpos.ne']
  have h0_lt : (0 : ℝ) < 1 - θ := by rw [h1mθ]; positivity
  have hnot_lt : ¬ ((M : ℝ) / (N : ℝ) < 1 - θ) := by rw [h1mθ]; exact lt_irrefl _
  have hM_ent : sfpEntropy θ ((M : ℝ) / (N : ℝ)) = 0 := by
    unfold sfpEntropy; exact ite_eq_right_iff.mpr (fun h => absurd h hnot_lt)
  have h0_ent : sfpEntropy θ 0 = ((M : ℝ) / (N : ℝ)) * Real.log ((N : ℝ) / (M : ℝ)) := by
    unfold sfpEntropy
    rw [ite_eq_left_iff.mpr (fun h => absurd h0_lt h), sub_zero, sub_zero, h1mθ]
    congr 2
    field_simp [hNpos.ne', hMpos.ne']
  have hent_diff :
      Real.exp ((N : ℝ) * (sfpEntropy θ ((M : ℝ) / (N : ℝ)) - sfpEntropy θ 0)) =
        (M : ℝ) ^ M / (N : ℝ) ^ M := by
    rw [hM_ent, h0_ent, Real.log_div hNpos.ne' hMpos.ne']
    have hmul : (N : ℝ) * (0 - (M : ℝ) / (N : ℝ) * (Real.log (N : ℝ) - Real.log (M : ℝ))) =
        (M : ℝ) * Real.log (M : ℝ) - (M : ℝ) * Real.log (N : ℝ) := by
      field_simp [hNpos.ne']; ring
    rw [hmul, Real.exp_sub]
    have he1 : Real.exp ((M : ℝ) * Real.log (M : ℝ)) = (M : ℝ) ^ M := by
      rw [mul_comm, ← Real.rpow_def_of_pos hMpos, Real.rpow_natCast]
    have he2 : Real.exp ((M : ℝ) * Real.log (N : ℝ)) = (N : ℝ) ^ M := by
      rw [mul_comm, ← Real.rpow_def_of_pos hNpos, Real.rpow_natCast]
    rw [he1, he2]
  rw [hent_diff]
  unfold tailKernel
  change Real.exp (M : ℝ) * (((M - 2).factorial : ℝ) / ((M - M).factorial : ℝ)) *
      ((N - M : ℕ) : ℝ) ^ (M - M) / (N : ℝ) ^ (M - 2) = _
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
  have hMfac : (M.factorial : ℝ) = (M : ℝ) * ((M - 1 : ℕ) : ℝ) * ((M - 2).factorial : ℝ) := by
    have h1 : M.factorial = M * (M - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
    have h2 : (M - 1).factorial = (M - 1) * (M - 2).factorial := by
      have := (Nat.mul_factorial_pred (show M - 1 ≠ 0 by omega)).symm
      simpa [show M - 1 - 1 = M - 2 by omega] using this
    rw [h1, h2]; push_cast; ring
  have hM2fac : ((M - 2).factorial : ℝ) = (M.factorial : ℝ) / ((M : ℝ) * ((M - 1 : ℕ) : ℝ)) := by
    have hden : (M : ℝ) * ((M - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 1 ≤ M - 1 := by omega
      positivity
    rw [eq_div_iff hden, mul_comm, hMfac]
  rw [hM2fac, factorial_eq_stirling hM1]
  have hexpM : (Real.exp 1) ^ M = Real.exp (M : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have hN_pow : (N : ℝ) ^ M = (N : ℝ) ^ 2 * (N : ℝ) ^ (M - 2) := by
    rw [← pow_add]; congr 1; omega
  rw [div_pow, hexpM, hN_pow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hM1_ne : ((M - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 1 ≤ M - 1 := by omega
    positivity
  have hexpM_ne : Real.exp (M : ℝ) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hNpos.ne', hMpos.ne', hM1_ne, hexpM_ne]

/-! ### Elementary calculus bounds on `sfpEntropy` -/

lemma log_one_sub_add_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log (1 - x) + x ≤ -x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t => Real.log (1 - t) + t + t ^ 2 / 2
  have hg_anti : AntitoneOn g (Set.Icc (0 : ℝ) x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) x) ?_ ?_ ?_
    · refine ContinuousOn.add (ContinuousOn.add ?_ continuousOn_id) ((continuousOn_pow 2).div_const 2)
      refine ContinuousOn.log (continuousOn_const.sub continuousOn_id) (fun t ht => ?_)
      linarith [ht.2]
    · intro t ht
      rw [interior_Icc] at ht
      have h1t : 1 - t ≠ 0 := by linarith [ht.2]
      have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
        simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).log h1t
      have hd2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        have h := (hasDerivAt_pow 2 t).div_const 2
        convert h using 1; ring
      exact ((hd1.add (hasDerivAt_id t)).add hd2).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h1t : 0 < 1 - t := by linarith [ht.2]
      have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
        simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).log h1t.ne'
      have hd2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        have h := (hasDerivAt_pow 2 t).div_const 2
        convert h using 1; ring
      have hdg : HasDerivAt g (-1 / (1 - t) + 1 + t) t := (hd1.add (hasDerivAt_id t)).add hd2
      rw [hdg.deriv]
      have hrew : -1 / (1 - t) + 1 + t = -(t ^ 2 / (1 - t)) := by field_simp [h1t.ne']; ring
      rw [hrew]
      exact neg_nonpos.mpr (div_nonneg (sq_nonneg t) h1t.le)
  have hle := hg_anti ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  simp only [g, sub_zero, Real.log_one, zero_add, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at hle
  linarith

lemma log_one_sub_add_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -x ^ 2 / 2 - x ^ 3 ≤ Real.log (1 - x) + x := by
  let g : ℝ → ℝ := fun t => Real.log (1 - t) + t + t ^ 2 / 2 + t ^ 3
  have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1 / 2)) ?_ ?_ ?_
    · refine ContinuousOn.add (ContinuousOn.add (ContinuousOn.add ?_ continuousOn_id)
        ((continuousOn_pow 2).div_const 2)) (continuousOn_pow 3)
      refine ContinuousOn.log (continuousOn_const.sub continuousOn_id) (fun t ht => ?_)
      linarith [ht.2]
    · intro t ht
      rw [interior_Icc] at ht
      have h1t : 1 - t ≠ 0 := by linarith [ht.2]
      have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
        simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).log h1t
      have hd2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        have h := (hasDerivAt_pow 2 t).div_const 2
        convert h using 1; ring
      have hd3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
        simpa using hasDerivAt_pow 3 t
      exact (((hd1.add (hasDerivAt_id t)).add hd2).add hd3).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h1t : 0 < 1 - t := by linarith [ht.2]
      have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
        simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).log h1t.ne'
      have hd2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        have h := (hasDerivAt_pow 2 t).div_const 2
        convert h using 1; ring
      have hd3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
        simpa using hasDerivAt_pow 3 t
      have hdg : HasDerivAt g (-1 / (1 - t) + 1 + t + 3 * t ^ 2) t :=
        ((hd1.add (hasDerivAt_id t)).add hd2).add hd3
      rw [hdg.deriv]
      have hrew : -1 / (1 - t) + 1 + t + 3 * t ^ 2 = t ^ 2 * (2 - 3 * t) / (1 - t) := by
        field_simp [h1t.ne']; ring
      rw [hrew]
      exact div_nonneg (mul_nonneg (sq_nonneg t) (by linarith [ht.2])) h1t.le
  have hge := hg_mono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  simp only [g, sub_zero, Real.log_one, zero_add, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at hge
  linarith

lemma hasDerivAt_sfpEntropy {θ u : ℝ} (hθ0 : 0 < θ) (hu_lt : u < 1 - θ) :
    HasDerivAt (sfpEntropy θ) (Real.log (1 - θ / (1 - u)) + θ / (1 - u)) u := by
  have h1mθu : 0 < 1 - θ - u := by linarith
  have h1mu : 0 < 1 - u := by linarith
  let f : ℝ → ℝ := fun t => (1 - θ - t) * Real.log ((1 - t) / (1 - θ - t))
  have hev : sfpEntropy θ =ᶠ[nhds u] f := by
    filter_upwards [eventually_lt_nhds hu_lt] with t ht
    simp [sfpEntropy, f, ht]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hd_a : HasDerivAt (fun t : ℝ => 1 - θ - t) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub (1 - θ)
  have hd_b : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
  have hd_q : HasDerivAt (fun t : ℝ => (1 - t) / (1 - θ - t))
      ((-1 * (1 - θ - u) - (1 - u) * (-1)) / (1 - θ - u) ^ 2) u :=
    hd_b.div hd_a h1mθu.ne'
  have hq_pos : 0 < (1 - u) / (1 - θ - u) := div_pos h1mu h1mθu
  have hd_log : HasDerivAt (fun t : ℝ => Real.log ((1 - t) / (1 - θ - t)))
      (((-1 * (1 - θ - u) - (1 - u) * (-1)) / (1 - θ - u) ^ 2) / ((1 - u) / (1 - θ - u))) u :=
    hd_q.log hq_pos.ne'
  have hd_prod := hd_a.mul hd_log
  convert hd_prod using 1
  have harg : 1 - θ / (1 - u) = (1 - θ - u) / (1 - u) := by field_simp [h1mu.ne']; ring
  rw [harg, Real.log_div h1mθu.ne' h1mu.ne', Real.log_div h1mu.ne' h1mθu.ne']
  field_simp [h1mθu.ne', h1mu.ne']
  ring

/-- Global upper bound `sfpEntropy θ u - sfpEntropy θ 0 ≤ -(θ^2 / 2) * u` on `[0, 1 - θ]`. -/
lemma sfpEntropy_sub_zero_le {θ u : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hu0 : 0 ≤ u) (hu_le : u ≤ 1 - θ) :
    sfpEntropy θ u - sfpEntropy θ 0 ≤ -(θ ^ 2 / 2) * u := by
  by_cases hu_lt : u < 1 - θ
  · let g : ℝ → ℝ := fun t => sfpEntropy θ t + (θ ^ 2 / 2) * t
    have hg_anti : AntitoneOn g (Set.Icc (0 : ℝ) u) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) u) ?_ ?_ ?_
      · intro t ht
        have hlt : t < 1 - θ := lt_of_le_of_lt ht.2 hu_lt
        have hd : HasDerivAt g (Real.log (1 - θ / (1 - t)) + θ / (1 - t) + θ ^ 2 / 2) t := by
          convert (hasDerivAt_sfpEntropy hθ0 hlt).add ((hasDerivAt_id t).const_mul (θ ^ 2 / 2)) using 1
          · funext y; simp [g]
          · ring
        exact hd.continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hlt : t < 1 - θ := lt_trans ht.2 hu_lt
        have hd : HasDerivAt g (Real.log (1 - θ / (1 - t)) + θ / (1 - t) + θ ^ 2 / 2) t := by
          convert (hasDerivAt_sfpEntropy hθ0 hlt).add ((hasDerivAt_id t).const_mul (θ ^ 2 / 2)) using 1
          · funext y; simp [g]
          · ring
        exact hd.differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hlt : t < 1 - θ := lt_trans ht.2 hu_lt
        have hd : HasDerivAt g (Real.log (1 - θ / (1 - t)) + θ / (1 - t) + θ ^ 2 / 2) t := by
          convert (hasDerivAt_sfpEntropy hθ0 hlt).add ((hasDerivAt_id t).const_mul (θ ^ 2 / 2)) using 1
          · funext y; simp [g]
          · ring
        rw [hd.deriv]
        set x := θ / (1 - t)
        have h1mt : 0 < 1 - t := by linarith
        have hx0 : 0 ≤ x := by positivity
        have hx1 : x < 1 := by
          dsimp only [x]; rw [div_lt_one h1mt]; linarith
        have hlog := log_one_sub_add_le hx0 hx1
        have hxge : θ ≤ x := by
          dsimp only [x]
          rw [le_div_iff₀ h1mt]
          have ht0 : 0 ≤ t := ht.1.le
          nlinarith
        have hxsq : θ ^ 2 ≤ x ^ 2 := by nlinarith
        linarith
    have hle := hg_anti ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    simp only [g, mul_zero, add_zero] at hle
    linarith
  · have hu_eq : u = 1 - θ := le_antisymm hu_le (not_lt.mp hu_lt)
    subst hu_eq
    have h1mθ : 0 < 1 - θ := by linarith
    have he1 : sfpEntropy θ (1 - θ) = 0 := by
      unfold sfpEntropy; exact ite_eq_right_iff.mpr (fun h => absurd h (lt_irrefl _))
    have he0 : sfpEntropy θ 0 = (1 - θ) * Real.log (1 / (1 - θ)) := by
      unfold sfpEntropy
      rw [ite_eq_left_iff.mpr (fun h => absurd h1mθ h), sub_zero, sub_zero]
    rw [he1, he0]
    have hlog_eq : Real.log (1 / (1 - θ)) = -Real.log (1 - θ) := by
      rw [one_div, Real.log_inv]
    rw [hlog_eq]
    have hlog_le : Real.log (1 - θ) ≤ -θ := by
      have := Real.log_le_sub_one_of_pos h1mθ
      linarith
    have h1 : (1 - θ) * Real.log (1 - θ) ≤ (1 - θ) * (-θ) :=
      mul_le_mul_of_nonneg_left hlog_le h1mθ.le
    have hrew : 0 - (1 - θ) * -Real.log (1 - θ) = (1 - θ) * Real.log (1 - θ) := by ring
    rw [hrew]
    have hθ_sq : θ ^ 2 / 2 ≤ θ := by nlinarith
    have h2 : (1 - θ) * (-θ) ≤ -(θ ^ 2 / 2) * (1 - θ) := by nlinarith
    linarith

/-- Local lower bound on `sfpEntropy θ u - sfpEntropy θ 0` when `θ / (1 - u) ≤ 1 / 2`. -/
lemma sfpEntropy_sub_zero_ge {θ u : ℝ} (hθ0 : 0 < θ) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hx_le : θ / (1 - u) ≤ 1 / 2) :
    -((1 / (2 * (1 - u) ^ 2) + θ / (1 - u) ^ 3) * θ ^ 2 * u) ≤
      sfpEntropy θ u - sfpEntropy θ 0 := by
  have h1mu : 0 < 1 - u := by linarith
  have hu_lt : u < 1 - θ := by
    have h1 : θ ≤ (1 - u) / 2 := by
      have := (div_le_iff₀ h1mu).mp hx_le; linarith
    linarith
  set C : ℝ := (1 / (2 * (1 - u) ^ 2) + θ / (1 - u) ^ 3) * θ ^ 2
  let g : ℝ → ℝ := fun t => sfpEntropy θ t + C * t
  have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) u) ?_ ?_ ?_
    · intro t ht
      have hlt : t < 1 - θ := lt_of_le_of_lt ht.2 hu_lt
      have hd : HasDerivAt g (Real.log (1 - θ / (1 - t)) + θ / (1 - t) + C) t := by
        convert (hasDerivAt_sfpEntropy hθ0 hlt).add ((hasDerivAt_id t).const_mul C) using 1
        · funext y; simp [g]
        · ring
      exact hd.continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hlt : t < 1 - θ := lt_trans ht.2 hu_lt
      have hd : HasDerivAt g (Real.log (1 - θ / (1 - t)) + θ / (1 - t) + C) t := by
        convert (hasDerivAt_sfpEntropy hθ0 hlt).add ((hasDerivAt_id t).const_mul C) using 1
        · funext y; simp [g]
        · ring
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hlt : t < 1 - θ := lt_trans ht.2 hu_lt
      have hd : HasDerivAt g (Real.log (1 - θ / (1 - t)) + θ / (1 - t) + C) t := by
        convert (hasDerivAt_sfpEntropy hθ0 hlt).add ((hasDerivAt_id t).const_mul C) using 1
        · funext y; simp [g]
        · ring
      rw [hd.deriv]
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      set x := θ / (1 - t)
      set x_max := θ / (1 - u)
      have hx0 : 0 ≤ x := by positivity
      have hx_le_max : x ≤ x_max :=
        div_le_div_of_nonneg_left hθ0.le h1mu (by linarith [ht.2])
      have hx_half : x ≤ 1 / 2 := le_trans hx_le_max hx_le
      have hlog := log_one_sub_add_ge hx0 hx_half
      have hC_eq : C = x_max ^ 2 / 2 + x_max ^ 3 := by
        dsimp only [C, x_max]; field_simp [h1mu.ne']
      rw [hC_eq]
      have hsq : x ^ 2 ≤ x_max ^ 2 := by nlinarith
      have hcube : x ^ 3 ≤ x_max ^ 3 := by nlinarith [sq_nonneg x, sq_nonneg x_max]
      linarith
  have hge := hg_mono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  simp only [g, mul_zero, add_zero] at hge
  linarith

/-! ### Global upper bound on `tailKernel` -/

lemma tailKernel_le_stirling_exp {N d s : ℕ} (hd1 : 1 ≤ d) (hdN : d + 2 ≤ N)
    (hs2 : 2 ≤ s) (hsM : s ≤ N - d) :
    let M := N - d
    tailKernel N d s ≤
      ((N : ℝ) ^ 2 / ((M : ℝ) * ((M - 1 : ℕ) : ℝ))) * Real.exp 1 *
      Real.sqrt ((M : ℝ) / ((max (M - s) 1 : ℕ) : ℝ)) *
      Real.exp (-((d : ℝ) / (N : ℝ)) ^ 2 * (s : ℝ) / 2) := by
  intro M
  have hN1 : 1 ≤ N := by omega
  have hM2 : 2 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM1pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by
    have : 1 ≤ M - 1 := by omega
    positivity
  set θ : ℝ := (d : ℝ) / (N : ℝ)
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by
    dsimp only [θ]; rw [div_lt_one hNpos]; exact_mod_cast (show d < N by omega)
  have hu0 : 0 ≤ (s : ℝ) / (N : ℝ) := by positivity
  have hu_le : (s : ℝ) / (N : ℝ) ≤ 1 - θ := by
    have h1 : 1 - θ = (M : ℝ) / (N : ℝ) := by
      dsimp only [θ, M]; rw [Nat.cast_sub (by omega)]; field_simp [hNpos.ne']
    rw [h1, div_le_div_iff_of_pos_right hNpos]; exact_mod_cast hsM
  have hent_le : (N : ℝ) * (sfpEntropy θ ((s : ℝ) / (N : ℝ)) - sfpEntropy θ 0) ≤
      -θ ^ 2 * (s : ℝ) / 2 := by
    have h := sfpEntropy_sub_zero_le hθ0 hθ1 hu0 hu_le
    have hmul := mul_le_mul_of_nonneg_left h hNpos.le
    have hrhs : (N : ℝ) * (-(θ ^ 2 / 2) * ((s : ℝ) / (N : ℝ))) = -θ ^ 2 * (s : ℝ) / 2 := by
      field_simp [hNpos.ne']
    linarith
  have hexp_le : Real.exp ((N : ℝ) * (sfpEntropy θ ((s : ℝ) / (N : ℝ)) - sfpEntropy θ 0)) ≤
      Real.exp (-θ ^ 2 * (s : ℝ) / 2) := Real.exp_le_exp.mpr hent_le
  by_cases hlt : s < M
  · rw [tailKernel_eq_stirling_entropy hd1 hdN hs2 hlt]
    have hm1 : 1 ≤ M - s := by omega
    have hmax : max (M - s) 1 = M - s := Nat.max_eq_left hm1
    rw [hmax]
    have hst_ratio : Stirling.stirlingSeq M / Stirling.stirlingSeq (M - s) ≤ Real.exp 1 := by
      have htop := stirlingSeq_le_exp_div_sqrt_two hM1
      have hbot : Real.sqrt Real.pi ≤ Stirling.stirlingSeq (M - s) :=
        Stirling.sqrt_pi_le_stirlingSeq (by omega)
      have hst_pos : 0 < Stirling.stirlingSeq (M - s) := by
        have h1 : M - s = (M - s - 1) + 1 := by omega
        rw [h1]; exact Stirling.stirlingSeq'_pos _
      rw [div_le_iff₀ hst_pos]
      have hge1 : (1 : ℝ) ≤ Real.sqrt 2 * Real.sqrt Real.pi := by
        have h2 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        rw [← Real.sqrt_mul (by norm_num)]
        exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
      have h2 : Real.exp 1 / Real.sqrt 2 ≤ Real.exp 1 * Real.sqrt Real.pi := by
        have hmul := mul_le_mul_of_nonneg_left hge1 (Real.exp_pos 1).le
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      exact le_trans htop (le_trans h2 (mul_le_mul_of_nonneg_left hbot (Real.exp_pos 1).le))
    have h1 : ((N : ℝ) ^ 2 / ((M : ℝ) * ((M - 1 : ℕ) : ℝ))) *
        (Stirling.stirlingSeq M / Stirling.stirlingSeq (M - s)) *
        Real.sqrt ((M : ℝ) / ((M - s : ℕ) : ℝ)) ≤
        ((N : ℝ) ^ 2 / ((M : ℝ) * ((M - 1 : ℕ) : ℝ))) * Real.exp 1 *
        Real.sqrt ((M : ℝ) / ((M - s : ℕ) : ℝ)) := by
      gcongr
    exact mul_le_mul h1 hexp_le (Real.exp_nonneg _) (by positivity)
  · have hseq : s = M := le_antisymm hsM (not_lt.mp hlt)
    subst hseq
    rw [tailKernel_eq_stirling_boundary hd1 hdN]
    have hmax : max (M - M) 1 = 1 := by simp
    rw [hmax, Nat.cast_one, div_one]
    have hst_le : Real.sqrt 2 * Stirling.stirlingSeq M ≤ Real.exp 1 := by
      have h := mul_le_mul_of_nonneg_left (stirlingSeq_le_exp_div_sqrt_two hM1) (Real.sqrt_nonneg 2)
      have hsqrt2 : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hsqrt2] at h
      exact h
    have h1 : ((N : ℝ) ^ 2 / ((M : ℝ) * ((M - 1 : ℕ) : ℝ))) *
        (Real.sqrt 2 * Stirling.stirlingSeq M) * Real.sqrt (M : ℝ) ≤
        ((N : ℝ) ^ 2 / ((M : ℝ) * ((M - 1 : ℕ) : ℝ))) * Real.exp 1 * Real.sqrt (M : ℝ) := by
      gcongr
    exact mul_le_mul h1 hexp_le (Real.exp_nonneg _) (by positivity)

/-! ### Theorem 5(i) window lower bound on `∑_{W × W} jointTreeProb` -/

private lemma exp_four_thirds_lt_four : Real.exp (4 / 3 : ℝ) < 4 := by
  have he_lt : Real.exp 1 < 11 / 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow3 : Real.exp (4 / 3 : ℝ) ^ 3 = (Real.exp 1) ^ 4 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
  have hlt64 : Real.exp (4 / 3 : ℝ) ^ 3 < (4 : ℝ) ^ 3 := by
    rw [hpow3]
    have h4 : (Real.exp 1) ^ 4 < (11 / 4 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num)
    linarith [show (11 / 4 : ℝ) ^ 4 < (4 : ℝ) ^ 3 by norm_num]
  exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) hlt64

private lemma window_const_ge :
    (1 / 128 : ℝ) ≤ (9 / 256 : ℝ) * (Real.sqrt (2 * Real.pi) / (4 * Real.exp 1 ^ 3)) * 8 := by
  have he_lt : Real.exp 1 < 11 / 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsqrt_gt : (12 / 5 : ℝ) < Real.sqrt (2 * Real.pi) := by
    have hsq : (12 / 5 : ℝ) ^ 2 < 2 * Real.pi := by linarith [Real.pi_gt_three]
    exact (Real.lt_sqrt (by norm_num)).mpr hsq
  have he3_lt : Real.exp 1 ^ 3 < (11 / 4 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num)
  have hquot : (12 / 5 : ℝ) / (4 * (11 / 4 : ℝ) ^ 3) <
      Real.sqrt (2 * Real.pi) / (4 * Real.exp 1 ^ 3) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  linarith [show (1 / 128 : ℝ) ≤ (9 / 256 : ℝ) * ((12 / 5 : ℝ) / (4 * (11 / 4 : ℝ) ^ 3)) * 8 by norm_num]

private lemma jointTreeProb_window_term_ge {N d k₁ k₂ : ℕ}
    (hd1 : 1 ≤ d) (hd_hi : 4 * d ≤ N) (hN128 : 128 ≤ N)
    (hk1_pos : 1 ≤ k₁) (hk2_pos : 1 ≤ k₂)
    (hk1_le : (k₁ : ℝ) ≤ ((N : ℝ) ^ 2 / (d : ℝ) ^ 2) / 2)
    (hk2_le : (k₂ : ℝ) ≤ ((N : ℝ) ^ 2 / (d : ℝ) ^ 2) / 2)
    (hs_le_N8 : k₁ + k₂ ≤ N / 8) :
    (Real.sqrt (2 * Real.pi) / (4 * (Real.exp 1) ^ 3)) * (8 / ((N : ℝ) ^ 2 / (d : ℝ) ^ 2) ^ 3) ≤
      jointTreeProb N d k₁ k₂ := by
  have hdN2 : d + 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  set X : ℝ := (N : ℝ) ^ 2 / (d : ℝ) ^ 2
  have hs_lt : k₁ + k₂ < N - d := by omega
  rw [jointTreeProb_factored_eq hdN2 hk1_pos hk2_pos hs_lt.le]
  have hb1 := borelWeight_ge hk1_pos
  have hb2 := borelWeight_ge hk2_pos
  have hkprod_le : ((k₁ : ℝ) * Real.sqrt (k₁ : ℝ)) * ((k₂ : ℝ) * Real.sqrt (k₂ : ℝ)) ≤ X ^ 3 / 8 := by
    have hsq1 : Real.sqrt (k₁ : ℝ) ≤ Real.sqrt (X / 2) := Real.sqrt_le_sqrt hk1_le
    have hsq2 : Real.sqrt (k₂ : ℝ) ≤ Real.sqrt (X / 2) := Real.sqrt_le_sqrt hk2_le
    have h1 : (k₁ : ℝ) * Real.sqrt (k₁ : ℝ) ≤ (X / 2) * Real.sqrt (X / 2) :=
      mul_le_mul hk1_le hsq1 (Real.sqrt_nonneg _) (by positivity)
    have h2 : (k₂ : ℝ) * Real.sqrt (k₂ : ℝ) ≤ (X / 2) * Real.sqrt (X / 2) :=
      mul_le_mul hk2_le hsq2 (Real.sqrt_nonneg _) (by positivity)
    have hprod := mul_le_mul h1 h2 (by positivity) (by positivity)
    have hsq : Real.sqrt (X / 2) * Real.sqrt (X / 2) = X / 2 := Real.mul_self_sqrt (by positivity)
    have hrhs : ((X / 2) * Real.sqrt (X / 2)) * ((X / 2) * Real.sqrt (X / 2)) = X ^ 3 / 8 := by
      calc _ = (X / 2) * (X / 2) * (Real.sqrt (X / 2) * Real.sqrt (X / 2)) := by ring
        _ = (X / 2) * (X / 2) * (X / 2) := by rw [hsq]
        _ = X ^ 3 / 8 := by ring
    linarith
  have hbw_prod : (8 / (Real.exp 1 ^ 2 * X ^ 3)) ≤ borelWeight k₁ * borelWeight k₂ := by
    have hmul := mul_le_mul hb1 hb2 (by positivity) (borelWeight_nonneg k₁)
    refine le_trans ?_ hmul
    have hrew1 : 1 / (Real.exp 1 * ((k₁ : ℝ) * Real.sqrt (k₁ : ℝ))) *
        (1 / (Real.exp 1 * ((k₂ : ℝ) * Real.sqrt (k₂ : ℝ)))) =
        1 / (Real.exp 1 ^ 2 * (((k₁ : ℝ) * Real.sqrt (k₁ : ℝ)) * ((k₂ : ℝ) * Real.sqrt (k₂ : ℝ)))) := by
      ring
    have hrew2 : 8 / (Real.exp 1 ^ 2 * X ^ 3) = 1 / (Real.exp 1 ^ 2 * (X ^ 3 / 8)) := by ring
    rw [hrew1, hrew2, one_div_le_one_div (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left hkprod_le (by positivity)
  have htk_ge : Real.sqrt (2 * Real.pi) / (4 * Real.exp 1) ≤ tailKernel N d (k₁ + k₂) := by
    rw [tailKernel_eq_stirling_entropy hd1 hdN2 (by omega) hs_lt]
    set M := N - d
    set m := M - (k₁ + k₂)
    set θ : ℝ := (d : ℝ) / (N : ℝ)
    set u : ℝ := ((k₁ + k₂ : ℕ) : ℝ) / (N : ℝ)
    have hM1 : 1 ≤ M := by omega
    have hm1 : 1 ≤ m := by omega
    have hM1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNsq_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 / ((M : ℝ) * ((M - 1 : ℕ) : ℝ)) := by
      rw [one_le_div (by positivity)]
      have h1 : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show M ≤ N by omega)
      have h2 : ((M - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show M - 1 ≤ N by omega)
      nlinarith
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((M : ℝ) / (m : ℝ)) := by
      refine (Real.le_sqrt (by norm_num) (by positivity)).mpr ?_
      rw [one_pow, one_le_div (by positivity)]
      exact_mod_cast (show m ≤ M by omega)
    have hst_ge : Real.sqrt (2 * Real.pi) / Real.exp 1 ≤
        Stirling.stirlingSeq M / Stirling.stirlingSeq m := by
      have htop : Real.sqrt Real.pi ≤ Stirling.stirlingSeq M :=
        Stirling.sqrt_pi_le_stirlingSeq (by omega)
      have hbot : Stirling.stirlingSeq m ≤ Real.exp 1 / Real.sqrt 2 :=
        stirlingSeq_le_exp_div_sqrt_two hm1
      have hstm_pos : 0 < Stirling.stirlingSeq m := by
        have h1 : m = (m - 1) + 1 := by omega
        rw [h1]; exact Stirling.stirlingSeq'_pos _
      rw [div_le_div_iff₀ (Real.exp_pos 1) hstm_pos]
      have hmul := mul_le_mul_of_nonneg_left hbot (Real.sqrt_nonneg (2 * Real.pi))
      have hrew : Real.sqrt (2 * Real.pi) * (Real.exp 1 / Real.sqrt 2) =
          Real.sqrt Real.pi * Real.exp 1 := by
        rw [Real.sqrt_mul (by norm_num)]
        have h2 : Real.sqrt 2 ≠ 0 := by positivity
        field_simp [h2]
      have h2 : Real.sqrt Real.pi * Real.exp 1 ≤ Stirling.stirlingSeq M * Real.exp 1 :=
        mul_le_mul_of_nonneg_right htop (Real.exp_pos 1).le
      linarith
    have hθ0 : 0 < θ := by positivity
    have hθ_le : θ ≤ 1 / 4 := by
      dsimp only [θ]; rw [div_le_div_iff₀ hNpos (by norm_num)]
      exact_mod_cast (show d * 4 ≤ 1 * N by omega)
    have hu0 : 0 ≤ u := by positivity
    have hu_le : u ≤ 1 / 8 := by
      dsimp only [u]; rw [div_le_div_iff₀ hNpos (by norm_num)]
      have : (k₁ + k₂) * 8 ≤ 1 * N := by omega
      exact_mod_cast this
    have hx_le : θ / (1 - u) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hent_ge := sfpEntropy_sub_zero_ge hθ0 hu0 (by linarith) hx_le
    have hcoeff_le : 1 / (2 * (1 - u) ^ 2) + θ / (1 - u) ^ 3 ≤ 4 / 3 := by
      have h1mu : (7 / 8 : ℝ) ≤ 1 - u := by linarith
      have h1 : 1 / (2 * (1 - u) ^ 2) ≤ 1 / (2 * (7 / 8 : ℝ) ^ 2) := by
        rw [one_div_le_one_div (by positivity) (by positivity)]; nlinarith
      have h2 : θ / (1 - u) ^ 3 ≤ (1 / 4 : ℝ) / (7 / 8 : ℝ) ^ 3 := by
        refine div_le_div₀ (by norm_num) hθ_le (by positivity) ?_
        exact pow_le_pow_left₀ (by norm_num) h1mu 3
      linarith [show (1 / (2 * (7 / 8 : ℝ) ^ 2) + (1 / 4 : ℝ) / (7 / 8 : ℝ) ^ 3) ≤ 4 / 3 by norm_num]
    have hθ2s_le1 : θ ^ 2 * ((k₁ + k₂ : ℕ) : ℝ) ≤ 1 := by
      have hs_le_X : ((k₁ + k₂ : ℕ) : ℝ) ≤ X := by push_cast; linarith
      have hrew : θ ^ 2 * X = 1 := by
        dsimp only [θ, X]; field_simp [hNpos.ne', hdpos.ne']
      have := mul_le_mul_of_nonneg_left hs_le_X (sq_nonneg θ)
      linarith
    have hNent_ge : -(4 / 3 : ℝ) ≤ (N : ℝ) * (sfpEntropy θ u - sfpEntropy θ 0) := by
      set C_u : ℝ := 1 / (2 * (1 - u) ^ 2) + θ / (1 - u) ^ 3
      set S_u : ℝ := θ ^ 2 * ((k₁ + k₂ : ℕ) : ℝ)
      have h1 := mul_le_mul_of_nonneg_left hent_ge hNpos.le
      have hNu : (N : ℝ) * u = ((k₁ + k₂ : ℕ) : ℝ) := by
        dsimp only [u]; field_simp [hNpos.ne']
      have hrew : (N : ℝ) * -(C_u * θ ^ 2 * u) = -C_u * S_u := by
        dsimp only [S_u]
        calc (N : ℝ) * -(C_u * θ ^ 2 * u) = -(C_u * θ ^ 2 * ((N : ℝ) * u)) := by ring
          _ = -C_u * (θ ^ 2 * ((k₁ + k₂ : ℕ) : ℝ)) := by rw [hNu]; ring
      have h1' : -C_u * S_u ≤ (N : ℝ) * (sfpEntropy θ u - sfpEntropy θ 0) := by
        rw [← hrew]; exact h1
      have hS_nn : 0 ≤ S_u := by dsimp only [S_u]; positivity
      have h2 : C_u * S_u ≤ 4 / 3 := by
        have := mul_le_mul hcoeff_le hθ2s_le1 hS_nn (by norm_num)
        linarith
      linarith
    have hexp_ge : (1 / 4 : ℝ) ≤ Real.exp ((N : ℝ) * (sfpEntropy θ u - sfpEntropy θ 0)) := by
      refine le_trans ?_ (Real.exp_le_exp.mpr hNent_ge)
      rw [Real.exp_neg, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num,
        inv_le_inv₀ (by norm_num) (Real.exp_pos _)]
      exact exp_four_thirds_lt_four.le
    have hprod1 : Real.sqrt (2 * Real.pi) / Real.exp 1 ≤
        ((N : ℝ) ^ 2 / ((M : ℝ) * ((M - 1 : ℕ) : ℝ))) *
        (Stirling.stirlingSeq M / Stirling.stirlingSeq m) *
        Real.sqrt ((M : ℝ) / (m : ℝ)) := by
      have hst_nn : 0 ≤ Stirling.stirlingSeq M / Stirling.stirlingSeq m :=
        le_trans (by positivity) hst_ge
      have hstep1 : Stirling.stirlingSeq M / Stirling.stirlingSeq m ≤
          ((N : ℝ) ^ 2 / ((M : ℝ) * ((M - 1 : ℕ) : ℝ))) *
          (Stirling.stirlingSeq M / Stirling.stirlingSeq m) :=
        le_mul_of_one_le_left hst_nn hNsq_ge1
      have hstep2 : ((N : ℝ) ^ 2 / ((M : ℝ) * ((M - 1 : ℕ) : ℝ))) *
          (Stirling.stirlingSeq M / Stirling.stirlingSeq m) ≤
          ((N : ℝ) ^ 2 / ((M : ℝ) * ((M - 1 : ℕ) : ℝ))) *
          (Stirling.stirlingSeq M / Stirling.stirlingSeq m) *
          Real.sqrt ((M : ℝ) / (m : ℝ)) :=
        le_mul_of_one_le_right (mul_nonneg (by positivity) hst_nn) hsqrt_ge1
      exact le_trans hst_ge (le_trans hstep1 hstep2)
    have hmul := mul_le_mul hprod1 hexp_ge (by norm_num) (le_trans (by positivity) hprod1)
    calc Real.sqrt (2 * Real.pi) / (4 * Real.exp 1)
        = (Real.sqrt (2 * Real.pi) / Real.exp 1) * (1 / 4) := by ring
      _ ≤ _ := hmul
  have hmul := mul_le_mul hbw_prod htk_ge (by positivity) (mul_nonneg (borelWeight_nonneg k₁) (borelWeight_nonneg k₂))
  calc (Real.sqrt (2 * Real.pi) / (4 * Real.exp 1 ^ 3)) * (8 / X ^ 3)
      = (8 / (Real.exp 1 ^ 2 * X ^ 3)) * (Real.sqrt (2 * Real.pi) / (4 * Real.exp 1)) := by ring
    _ ≤ _ := hmul

/-- For `8 * N ≤ d^2`, `4 * d ≤ N`, `2 ≤ N`, the window `W = [⌈N^2/(4d^2)⌉, ⌊N^2/(2d^2)⌋]`
satisfies `∑_{k₁, k₂ ∈ W} jointTreeProb N d k₁ k₂ ≥ (1 / 128) * (d / N)^2`. -/
theorem jointTreeProb_window_sum_lower_bound {N d : ℕ}
    (hN2 : 2 ≤ N) (hd_lo : 8 * N ≤ d ^ 2) (hd_hi : 4 * d ≤ N) :
    let a : ℕ := Nat.ceil ((N : ℝ) ^ 2 / (4 * (d : ℝ) ^ 2))
    let b : ℕ := Nat.floor ((N : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2))
    4 ≤ a ∧ a ≤ b ∧ 2 * b ≤ N / 8 ∧ 2 * b ≤ N - d ∧
    (1 / 128 : ℝ) * ((d : ℝ) / (N : ℝ)) ^ 2 ≤
      ∑ k₁ ∈ Finset.Icc a b, ∑ k₂ ∈ Finset.Icc a b, jointTreeProb N d k₁ k₂ := by
  intro a b
  have hd1 : 1 ≤ d := by nlinarith
  have hd32 : 32 ≤ d := by nlinarith
  have hN128 : 128 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  set X : ℝ := (N : ℝ) ^ 2 / (d : ℝ) ^ 2
  have hX4 : (N : ℝ) ^ 2 / (4 * (d : ℝ) ^ 2) = X / 4 := by dsimp only [X]; ring
  have hX2 : (N : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2) = X / 2 := by dsimp only [X]; ring
  have hX_ge16 : (16 : ℝ) ≤ X := by
    dsimp only [X]
    rw [le_div_iff₀ (by positivity)]
    have h4 : 4 * (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hd_hi
    nlinarith
  have hX_le : X ≤ (N : ℝ) / 8 := by
    dsimp only [X]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h8 : 8 * (N : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast hd_lo
    nlinarith
  have ha_ge_real : X / 4 ≤ (a : ℝ) := by
    rw [← hX4]; exact Nat.le_ceil _
  have ha_lt_real : (a : ℝ) < X / 4 + 1 := by
    rw [← hX4]; exact Nat.ceil_lt_add_one (by positivity)
  have hb_le_real : (b : ℝ) ≤ X / 2 := by
    rw [← hX2]; exact Nat.floor_le (by positivity)
  have hb_gt_real : X / 2 - 1 < (b : ℝ) := by
    rw [← hX2]; exact Nat.sub_one_lt_floor _
  have ha_ge4 : 4 ≤ a := by
    have : (4 : ℝ) ≤ (a : ℝ) := by linarith
    exact_mod_cast this
  have ha_le_b : a ≤ b := by
    have hab_real : (a : ℝ) < (b : ℝ) := by linarith
    exact le_of_lt (Nat.cast_lt.mp hab_real)
  have h2b_le_N8 : 2 * b ≤ N / 8 := by
    have h16b : 16 * b ≤ N := by
      have : ((16 * b : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have h2b_le_M : 2 * b ≤ N - d := by omega
  refine ⟨ha_ge4, ha_le_b, h2b_le_N8, h2b_le_M, ?_⟩
  -- Count of elements in `Icc a b` is at least `(3 / 16) * X`.
  have hW_card : (3 / 16 : ℝ) * X ≤ ((Finset.Icc a b).card : ℝ) := by
    rw [Nat.card_Icc]
    have hcast : ((b + 1 - a : ℕ) : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]
    linarith
  -- Sum over `W × W`.
  set c0 : ℝ := Real.sqrt (2 * Real.pi) / (4 * Real.exp 1 ^ 3)
  have hc0_pos : 0 < c0 := by dsimp only [c0]; positivity
  have hsum_ge :
      ((Finset.Icc a b).card : ℝ) ^ 2 * (c0 * (8 / X ^ 3)) ≤
        ∑ k₁ ∈ Finset.Icc a b, ∑ k₂ ∈ Finset.Icc a b, jointTreeProb N d k₁ k₂ := by
    calc ((Finset.Icc a b).card : ℝ) ^ 2 * (c0 * (8 / X ^ 3))
        = ∑ _k₁ ∈ Finset.Icc a b, ∑ _k₂ ∈ Finset.Icc a b, (c0 * (8 / X ^ 3)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum (fun k₁ hk₁ => Finset.sum_le_sum (fun k₂ hk₂ => by
          have hk₁' := Finset.mem_Icc.mp hk₁
          have hk₂' := Finset.mem_Icc.mp hk₂
          exact jointTreeProb_window_term_ge hd1 hd_hi hN128 (by omega) (by omega)
            (le_trans (by exact_mod_cast hk₁'.2) hb_le_real)
            (le_trans (by exact_mod_cast hk₂'.2) hb_le_real) (by omega)))
  refine le_trans ?_ hsum_ge
  have hW_sq : (9 / 256 : ℝ) * X ^ 2 ≤ ((Finset.Icc a b).card : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hW_card 2
    linarith [show ((3 / 16 : ℝ) * X) ^ 2 = (9 / 256 : ℝ) * X ^ 2 by ring]
  have hconst_ge : (1 / 128 : ℝ) ≤ (9 / 256 : ℝ) * c0 * 8 := window_const_ge
  have hinvX : 1 / X = ((d : ℝ) / (N : ℝ)) ^ 2 := by
    dsimp only [X]; field_simp [hNpos.ne', hdpos.ne']
  have hXne : X ≠ 0 := by positivity
  have hX_split : (1 : ℝ) / X = X ^ 2 * (1 / X ^ 3) := by
    rw [one_div, one_div, show X ^ 3 = X ^ 2 * X by ring, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 hXne), one_mul]
  calc (1 / 128 : ℝ) * ((d : ℝ) / (N : ℝ)) ^ 2
      = (1 / 128 : ℝ) * (1 / X) := by rw [hinvX]
    _ ≤ ((9 / 256 : ℝ) * c0 * 8) * (1 / X) :=
        mul_le_mul_of_nonneg_right hconst_ge (by positivity)
    _ = ((9 / 256 : ℝ) * X ^ 2) * (c0 * (8 / X ^ 3)) := by
        rw [hX_split]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hW_sq (by positivity)

/-! ### Theorem 6(ii) main-region envelope and tail decay -/

/-- Main-region upper bound on `jointTreeProb N d k₁ k₂` for `k₁ + k₂ ≤ (N - d) / 2`. -/
theorem jointTreeProb_main_upper_bound {N d k₁ k₂ : ℕ}
    (hd1 : 1 ≤ d) (hd_hi : 4 * d ≤ N) (hN8 : 8 ≤ N)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hmain : k₁ + k₂ ≤ (N - d) / 2) :
    jointTreeProb N d k₁ k₂ ≤
      (4 * Real.exp 1) * (1 / ((k₁ : ℝ) * Real.sqrt (k₁ : ℝ))) *
        (1 / ((k₂ : ℝ) * Real.sqrt (k₂ : ℝ))) *
        Real.exp (-((d : ℝ) / (N : ℝ)) ^ 2 * ((k₁ + k₂ : ℕ) : ℝ) / 2) := by
  have hdN2 : d + 2 ≤ N := by omega
  have hM : 6 ≤ N - d := by omega
  have hsM : k₁ + k₂ ≤ N - d := by omega
  rw [jointTreeProb_factored_eq hdN2 hk₁ hk₂ hsM]
  have hb1 : borelWeight k₁ ≤ 1 / ((k₁ : ℝ) * Real.sqrt (k₁ : ℝ)) := by
    refine le_trans (borelWeight_le hk₁) ?_
    have hge1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [Real.pi_gt_three])
    rw [one_div_le_one_div (by positivity) (by positivity)]
    exact le_mul_of_one_le_left (by positivity) hge1
  have hb2 : borelWeight k₂ ≤ 1 / ((k₂ : ℝ) * Real.sqrt (k₂ : ℝ)) := by
    refine le_trans (borelWeight_le hk₂) ?_
    have hge1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [Real.pi_gt_three])
    rw [one_div_le_one_div (by positivity) (by positivity)]
    exact le_mul_of_one_le_left (by positivity) hge1
  have htk := tailKernel_le_stirling_exp hd1 hdN2 (show 2 ≤ k₁ + k₂ by omega) hsM
  set M := N - d
  have hNsq_le : (N : ℝ) ^ 2 / ((M : ℝ) * ((M - 1 : ℕ) : ℝ)) ≤ 8 / 3 := by
    have hM_ge : (3 / 4 : ℝ) * (N : ℝ) ≤ (M : ℝ) := by
      have : 3 * N ≤ 4 * M := by omega
      have h : (3 * (N : ℝ)) ≤ 4 * (M : ℝ) := by exact_mod_cast this
      linarith
    have hM1_ge : (1 / 2 : ℝ) * (N : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by
      have : N ≤ 2 * (M - 1) := by omega
      have h : (N : ℝ) ≤ 2 * ((M - 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hM1pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by
      have : 1 ≤ M - 1 := by omega
      positivity
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hsqrt_le : Real.sqrt ((M : ℝ) / ((max (M - (k₁ + k₂)) 1 : ℕ) : ℝ)) ≤ 3 / 2 := by
    have h1 : M - (k₁ + k₂) ≥ M / 2 := by omega
    have h2 : (M : ℝ) / ((max (M - (k₁ + k₂)) 1 : ℕ) : ℝ) ≤ 9 / 4 := by
      have hm1 : 1 ≤ M - (k₁ + k₂) := by omega
      rw [Nat.max_eq_left hm1]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : M * 4 ≤ 9 * (M - (k₁ + k₂)) := by omega
      exact_mod_cast this
    exact (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have htk_le : tailKernel N d (k₁ + k₂) ≤
      (4 * Real.exp 1) * Real.exp (-((d : ℝ) / (N : ℝ)) ^ 2 * ((k₁ + k₂ : ℕ) : ℝ) / 2) := by
    refine le_trans htk (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    have h1 : ((N : ℝ) ^ 2 / ((M : ℝ) * ((M - 1 : ℕ) : ℝ))) * Real.exp 1 ≤ (8 / 3) * Real.exp 1 :=
      mul_le_mul_of_nonneg_right hNsq_le (Real.exp_pos 1).le
    have h2 := mul_le_mul h1 hsqrt_le (Real.sqrt_nonneg _) (by positivity)
    linarith
  have hprod12 : borelWeight k₁ * borelWeight k₂ ≤
      (1 / ((k₁ : ℝ) * Real.sqrt (k₁ : ℝ))) * (1 / ((k₂ : ℝ) * Real.sqrt (k₂ : ℝ))) :=
    mul_le_mul hb1 hb2 (borelWeight_nonneg k₂) (by positivity)
  have htk_nn : 0 ≤ tailKernel N d (k₁ + k₂) := by unfold tailKernel; positivity
  have hfinal := mul_le_mul hprod12 htk_le htk_nn (by positivity)
  linarith

/-- Telescoping bound `∑_{k=1}^n 1 / √k ≤ 2 * √n`. -/
lemma sum_inv_sqrt_le (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (1 / Real.sqrt (k : ℝ)) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hstep : 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) := by
      have hpos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := by positivity
      have hsum_pos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ) := by positivity
      have hdiff : (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
          (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) = 1 := by
        have h1 : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
        have h2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
        push_cast at h1 ⊢
        nlinarith
      have hle2 : Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        have : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
        linarith
      rw [div_le_iff₀ hpos]
      nlinarith
    linarith

/-- Exponentially decaying tail bound for the `k₁ + k₂ > (N - d) / 2` slice of `sfpFiniteYield`. -/
theorem sfpFiniteYield_tail_le {N d w K₂ : ℕ}
    (hw : 1 ≤ w) (hd1 : 1 ≤ d) (hd_hi : 4 * d ≤ N) (hN8 : 8 ≤ N) :
    ((N : ℝ) / (2 * (w : ℝ))) *
      ∑ k₁ ∈ Finset.Icc 1 (N - d - 1),
        ∑ k₂ ∈ (Finset.Icc 1 (N - d - k₁)).filter (fun k₂ => (N - d) / 2 < k₁ + k₂),
          jointTreeProb N d k₁ k₂ * sfpTreeHitProb N w K₂ k₁ k₂ ≤
      200 * Real.exp 1 * (((w + K₂ : ℕ) : ℝ) / (w : ℝ)) *
        Real.exp (-((d : ℝ) ^ 2 / (N : ℝ)) / 8) := by
  set M := N - d
  have hdN2 : d + 2 ≤ N := by omega
  have hM6 : 6 ≤ M := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hwpos : (0 : ℝ) < (w : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  -- Bernoulli bound: `sfpTreeHitProb N w K₂ k₁ k₂ ≤ ((w + K₂) / N) * min k₁ k₂`.
  have hhit_le : ∀ k₁ k₂ : ℕ, k₁ + k₂ ≤ M →
      sfpTreeHitProb N w K₂ k₁ k₂ ≤ (((w + K₂ : ℕ) : ℝ) / (N : ℝ)) * ((min k₁ k₂ : ℕ) : ℝ) := by
    intro k₁ k₂ hle
    have hprod := sfpTreeHitProb_le_prod (N := N) (w := w) (K₂ := K₂) (k₁ := k₁) (k₂ := k₂)
      (show 1 ≤ N by omega) (by omega)
    dsimp only at hprod
    have hbern : ∀ k : ℕ, k ≤ N →
        0 ≤ 1 - (1 - (k : ℝ) / (N : ℝ)) ^ (w + K₂) ∧
        1 - (1 - (k : ℝ) / (N : ℝ)) ^ (w + K₂) ≤ 1 ∧
        1 - (1 - (k : ℝ) / (N : ℝ)) ^ (w + K₂) ≤ (((w + K₂ : ℕ) : ℝ) / (N : ℝ)) * (k : ℝ) := by
      intro k hkN
      have hx0 : 0 ≤ (k : ℝ) / (N : ℝ) := by positivity
      have hx1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hkN)
      have h1mx0 : 0 ≤ 1 - (k : ℝ) / (N : ℝ) := by linarith
      have h1mx1 : 1 - (k : ℝ) / (N : ℝ) ≤ 1 := by linarith
      refine ⟨by linarith [pow_le_one₀ h1mx0 h1mx1 (n := w + K₂)],
        by linarith [pow_nonneg h1mx0 (w + K₂)], ?_⟩
      have hb : 1 - ((w + K₂ : ℕ) : ℝ) * ((k : ℝ) / (N : ℝ)) ≤ (1 - (k : ℝ) / (N : ℝ)) ^ (w + K₂) := by
        have h := one_add_mul_le_pow (a := -((k : ℝ) / (N : ℝ))) (by linarith) (w + K₂)
        have h1 : 1 + -((k : ℝ) / (N : ℝ)) = 1 - (k : ℝ) / (N : ℝ) := by ring
        rw [h1] at h
        linarith
      have hrew : (((w + K₂ : ℕ) : ℝ) / (N : ℝ)) * (k : ℝ) = ((w + K₂ : ℕ) : ℝ) * ((k : ℝ) / (N : ℝ)) := by ring
      linarith
    have hb1 := hbern k₁ (by omega)
    have hb2 := hbern k₂ (by omega)
    have hle1 : sfpTreeHitProb N w K₂ k₁ k₂ ≤ (((w + K₂ : ℕ) : ℝ) / (N : ℝ)) * (k₁ : ℝ) := by
      have h1 : (1 - (1 - (k₁ : ℝ) / (N : ℝ)) ^ (w + K₂)) * (1 - (1 - (k₂ : ℝ) / (N : ℝ)) ^ (w + K₂)) ≤
          ((((w + K₂ : ℕ) : ℝ) / (N : ℝ)) * (k₁ : ℝ)) * 1 :=
        mul_le_mul hb1.2.2 hb2.2.1 hb2.1 (by positivity)
      linarith
    have hle2 : sfpTreeHitProb N w K₂ k₁ k₂ ≤ (((w + K₂ : ℕ) : ℝ) / (N : ℝ)) * (k₂ : ℝ) := by
      have h1 : (1 - (1 - (k₁ : ℝ) / (N : ℝ)) ^ (w + K₂)) * (1 - (1 - (k₂ : ℝ) / (N : ℝ)) ^ (w + K₂)) ≤
          1 * ((((w + K₂ : ℕ) : ℝ) / (N : ℝ)) * (k₂ : ℝ)) :=
        mul_le_mul hb1.2.1 hb2.2.2 hb2.1 (by norm_num)
      linarith
    by_cases h12 : k₁ ≤ k₂
    · rw [Nat.min_eq_left h12]; exact hle1
    · rw [Nat.min_eq_right (le_of_not_ge h12)]; exact hle2
  -- Group the double sum by `s = k₁ + k₂ ∈ Icc (M / 2 + 1) M`.
  have hreidx :
      ∑ k₁ ∈ Finset.Icc 1 (M - 1),
        ∑ k₂ ∈ (Finset.Icc 1 (M - k₁)).filter (fun k₂ => M / 2 < k₁ + k₂),
          jointTreeProb N d k₁ k₂ * sfpTreeHitProb N w K₂ k₁ k₂ =
      ∑ s ∈ Finset.Icc (M / 2 + 1) M,
        ∑ k₁ ∈ Finset.Icc 1 (s - 1),
          jointTreeProb N d k₁ (s - k₁) * sfpTreeHitProb N w K₂ k₁ (s - k₁) := by
    let P := (Finset.Icc 1 (M - 1)).sigma (fun k₁ =>
      (Finset.Icc 1 (M - k₁)).filter (fun k₂ => M / 2 < k₁ + k₂))
    let Q := (Finset.Icc (M / 2 + 1) M).sigma (fun s => Finset.Icc 1 (s - 1))
    have hL : ∑ k₁ ∈ Finset.Icc 1 (M - 1),
          ∑ k₂ ∈ (Finset.Icc 1 (M - k₁)).filter (fun k₂ => M / 2 < k₁ + k₂),
            jointTreeProb N d k₁ k₂ * sfpTreeHitProb N w K₂ k₁ k₂ =
        ∑ p ∈ P, jointTreeProb N d p.1 p.2 * sfpTreeHitProb N w K₂ p.1 p.2 :=
      (Finset.sum_sigma (Finset.Icc 1 (M - 1))
        (fun k₁ => (Finset.Icc 1 (M - k₁)).filter (fun k₂ => M / 2 < k₁ + k₂))
        (fun p : Σ _ : ℕ, ℕ => jointTreeProb N d p.1 p.2 * sfpTreeHitProb N w K₂ p.1 p.2)).symm
    have hR : ∑ s ∈ Finset.Icc (M / 2 + 1) M,
          ∑ k₁ ∈ Finset.Icc 1 (s - 1),
            jointTreeProb N d k₁ (s - k₁) * sfpTreeHitProb N w K₂ k₁ (s - k₁) =
        ∑ q ∈ Q, jointTreeProb N d q.2 (q.1 - q.2) * sfpTreeHitProb N w K₂ q.2 (q.1 - q.2) :=
      (Finset.sum_sigma (Finset.Icc (M / 2 + 1) M)
        (fun s => Finset.Icc 1 (s - 1))
        (fun q : Σ _ : ℕ, ℕ => jointTreeProb N d q.2 (q.1 - q.2) * sfpTreeHitProb N w K₂ q.2 (q.1 - q.2))).symm
    rw [hL, hR]
    refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨k₁, k₂⟩ hp
      obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hp
      dsimp only at h1 h2
      have h1' := Finset.mem_Icc.mp h1
      obtain ⟨h2a, h2b⟩ := Finset.mem_filter.mp h2
      have h2a' := Finset.mem_Icc.mp h2a
      refine Finset.mem_sigma.mpr ⟨?_, ?_⟩ <;> dsimp only
      · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _ heq
      have h1 : a₁ + a₂ = b₁ + b₂ := congrArg Sigma.fst heq
      have h2 : a₁ = b₁ := by simpa using (Sigma.mk.inj_iff.mp heq).2
      have ha2 : a₂ = b₂ := by omega
      subst h2; subst ha2; rfl
    · intro ⟨s, k₁⟩ hq
      obtain ⟨hs, hk₁⟩ := Finset.mem_sigma.mp hq
      dsimp only at hs hk₁
      have hs' := Finset.mem_Icc.mp hs
      have hk₁' := Finset.mem_Icc.mp hk₁
      refine ⟨⟨k₁, s - k₁⟩, ?_, ?_⟩
      · refine Finset.mem_sigma.mpr ⟨?_, ?_⟩ <;> dsimp only
        · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · dsimp only
        have hs_eq : k₁ + (s - k₁) = s := by omega
        rw [hs_eq]
    · intro ⟨k₁, k₂⟩ _
      dsimp only
      simp only [Nat.add_sub_cancel_left]
  rw [hreidx]
  -- Bound each `s`-slice (`M / 2 + 1 ≤ s ≤ M`).
  have hslice : ∀ s ∈ Finset.Icc (M / 2 + 1) M,
      ((N : ℝ) / (2 * (w : ℝ))) *
        ∑ k₁ ∈ Finset.Icc 1 (s - 1),
          jointTreeProb N d k₁ (s - k₁) * sfpTreeHitProb N w K₂ k₁ (s - k₁) ≤
        (((w + K₂ : ℕ) : ℝ) / (w : ℝ)) * (32 * Real.exp 1) *
          (1 / Real.sqrt (M : ℝ)) * (1 / Real.sqrt ((max (M - s) 1 : ℕ) : ℝ)) *
          Real.exp (-((d : ℝ) ^ 2 / (N : ℝ)) / 8) := by
    intro s hs
    have hs' := Finset.mem_Icc.mp hs
    have hs2 : 2 ≤ s := by omega
    have hs_ge_M2 : (M : ℝ) / 2 ≤ (s : ℝ) := by
      have : M ≤ 2 * s := by omega
      have h : (M : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast this
      linarith
    -- Factor out `tailKernel N d s` and use `hhit_le`.
    have hterm : ∀ k₁ ∈ Finset.Icc 1 (s - 1),
        jointTreeProb N d k₁ (s - k₁) * sfpTreeHitProb N w K₂ k₁ (s - k₁) ≤
          (((w + K₂ : ℕ) : ℝ) / (N : ℝ)) * tailKernel N d s *
            (((min k₁ (s - k₁) : ℕ) : ℝ) * borelWeight k₁ * borelWeight (s - k₁)) := by
      intro k₁ hk₁
      have hk₁' := Finset.mem_Icc.mp hk₁
      have hsum_s : k₁ + (s - k₁) = s := by omega
      rw [jointTreeProb_factored_eq hdN2 hk₁'.1 (by omega) (by omega), hsum_s]
      have hhit := hhit_le k₁ (s - k₁) (by omega)
      have hnn : 0 ≤ borelWeight k₁ * borelWeight (s - k₁) * tailKernel N d s := by
        have : 0 ≤ tailKernel N d s := by unfold tailKernel; positivity
        exact mul_nonneg (mul_nonneg (borelWeight_nonneg _) (borelWeight_nonneg _)) this
      have hmul := mul_le_mul_of_nonneg_left hhit hnn
      linarith
    have hbw_sum :
        ∑ k₁ ∈ Finset.Icc 1 (s - 1),
          ((min k₁ (s - k₁) : ℕ) : ℝ) * borelWeight k₁ * borelWeight (s - k₁) ≤
          16 / (M : ℝ) := by
      -- Split `Icc 1 (s - 1)` into `k₁ ≤ s / 2` and `s / 2 < k₁`, each bounded by `8 / M`.
      have hhalf : ∀ k₁ ∈ Finset.Icc 1 (s / 2),
          ((k₁ : ℝ) * borelWeight k₁ * borelWeight (s - k₁)) ≤
            (1 / Real.sqrt (k₁ : ℝ)) * (1 / (((s : ℝ) / 2) * Real.sqrt ((s : ℝ) / 2))) := by
        intro k₁ hk₁
        have hk₁' := Finset.mem_Icc.mp hk₁
        have hk2_ge : (s : ℝ) / 2 ≤ ((s - k₁ : ℕ) : ℝ) := by
          have : s ≤ 2 * (s - k₁) := by omega
          have h : (s : ℝ) ≤ 2 * ((s - k₁ : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have hge1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
          (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [Real.pi_gt_three])
        have hk1_pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr (by omega)
        have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsk1_pos : (0 : ℝ) < ((s - k₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hb1 : borelWeight k₁ ≤ 1 / ((k₁ : ℝ) * Real.sqrt (k₁ : ℝ)) := by
          refine le_trans (borelWeight_le hk₁'.1) ?_
          rw [one_div_le_one_div (by positivity) (by positivity)]
          exact le_mul_of_one_le_left (by positivity) hge1
        have hb2 : borelWeight (s - k₁) ≤ 1 / (((s : ℝ) / 2) * Real.sqrt ((s : ℝ) / 2)) := by
          refine le_trans (borelWeight_le (by omega)) ?_
          rw [one_div_le_one_div (by positivity) (by positivity)]
          have h1 : ((s : ℝ) / 2) * Real.sqrt ((s : ℝ) / 2) ≤
              ((s - k₁ : ℕ) : ℝ) * Real.sqrt ((s - k₁ : ℕ) : ℝ) :=
            mul_le_mul hk2_ge (Real.sqrt_le_sqrt hk2_ge) (Real.sqrt_nonneg _) (by positivity)
          exact le_trans h1 (le_mul_of_one_le_left (by positivity) hge1)
        have hkb1 : (k₁ : ℝ) * borelWeight k₁ ≤ 1 / Real.sqrt (k₁ : ℝ) := by
          have h := mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg k₁)
          have hk1_ne : (k₁ : ℝ) ≠ 0 := by
            have : 1 ≤ k₁ := hk₁'.1; positivity
          have hrew : (k₁ : ℝ) * (1 / ((k₁ : ℝ) * Real.sqrt (k₁ : ℝ))) = 1 / Real.sqrt (k₁ : ℝ) := by
            field_simp [hk1_ne]
          linarith
        exact mul_le_mul hkb1 hb2 (borelWeight_nonneg _) (by positivity)
      have hsum_half : ∑ k₁ ∈ Finset.Icc 1 (s / 2),
          ((k₁ : ℝ) * borelWeight k₁ * borelWeight (s - k₁)) ≤ 8 / (M : ℝ) := by
        calc ∑ k₁ ∈ Finset.Icc 1 (s / 2), ((k₁ : ℝ) * borelWeight k₁ * borelWeight (s - k₁))
            ≤ ∑ k₁ ∈ Finset.Icc 1 (s / 2),
                (1 / Real.sqrt (k₁ : ℝ)) * (1 / (((s : ℝ) / 2) * Real.sqrt ((s : ℝ) / 2))) :=
              Finset.sum_le_sum hhalf
          _ = (∑ k₁ ∈ Finset.Icc 1 (s / 2), (1 / Real.sqrt (k₁ : ℝ))) *
                (1 / (((s : ℝ) / 2) * Real.sqrt ((s : ℝ) / 2))) := (Finset.sum_mul _ _ _).symm
          _ ≤ (2 * Real.sqrt ((s / 2 : ℕ) : ℝ)) * (1 / (((s : ℝ) / 2) * Real.sqrt ((s : ℝ) / 2))) :=
              mul_le_mul_of_nonneg_right (sum_inv_sqrt_le (s / 2)) (by positivity)
          _ ≤ (2 * Real.sqrt ((s : ℝ) / 2)) * (1 / (((s : ℝ) / 2) * Real.sqrt ((s : ℝ) / 2))) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)) (by positivity)
              have : 2 * (s / 2) ≤ s := Nat.mul_div_le s 2
              have h : 2 * ((s / 2 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast this
              linarith
          _ = 4 / (s : ℝ) := by
              have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
              have hsq_pos : 0 < Real.sqrt ((s : ℝ) / 2) := by positivity
              field_simp [hs_pos.ne', hsq_pos.ne']; ring
          _ ≤ 8 / (M : ℝ) := by
              have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
              rw [div_le_div_iff₀ hs_pos hMpos]
              linarith
      -- Split `Icc 1 (s - 1)` by `k₁ ≤ s / 2` vs `s / 2 < k₁`, mapping the second half via `k₁ ↦ s - k₁`.
      have hsplit_Icc : Finset.Icc 1 (s - 1) =
          Finset.Icc 1 (s / 2) ∪ Finset.Icc (s / 2 + 1) (s - 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj_Icc : Disjoint (Finset.Icc 1 (s / 2)) (Finset.Icc (s / 2 + 1) (s - 1)) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit_Icc, Finset.sum_union hdisj_Icc]
      have hleft : ∑ k₁ ∈ Finset.Icc 1 (s / 2),
          ((min k₁ (s - k₁) : ℕ) : ℝ) * borelWeight k₁ * borelWeight (s - k₁) ≤ 8 / (M : ℝ) := by
        refine le_trans (Finset.sum_le_sum (fun k₁ hk₁ => ?_)) hsum_half
        have hk₁' := Finset.mem_Icc.mp hk₁
        rw [Nat.min_eq_left (by omega)]
      have hright : ∑ k₁ ∈ Finset.Icc (s / 2 + 1) (s - 1),
          ((min k₁ (s - k₁) : ℕ) : ℝ) * borelWeight k₁ * borelWeight (s - k₁) ≤ 8 / (M : ℝ) := by
        have hbij : ∑ k₁ ∈ Finset.Icc (s / 2 + 1) (s - 1),
              ((min k₁ (s - k₁) : ℕ) : ℝ) * borelWeight k₁ * borelWeight (s - k₁) ≤
            ∑ k₂ ∈ Finset.Icc 1 (s / 2), ((k₂ : ℝ) * borelWeight k₂ * borelWeight (s - k₂)) := by
          have hinj : ∑ k₁ ∈ Finset.Icc (s / 2 + 1) (s - 1),
                ((min k₁ (s - k₁) : ℕ) : ℝ) * borelWeight k₁ * borelWeight (s - k₁) =
              ∑ k₂ ∈ (Finset.Icc (s / 2 + 1) (s - 1)).image (fun k₁ => s - k₁),
                ((k₂ : ℝ) * borelWeight k₂ * borelWeight (s - k₂)) := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl (fun k₁ hk₁ => ?_)
              have hk₁' := Finset.mem_Icc.mp hk₁
              rw [Nat.min_eq_right (by omega), show s - (s - k₁) = k₁ by omega]
              ring
            · intro a ha b hb hab
              have ha' := Finset.mem_Icc.mp ha
              have hb' := Finset.mem_Icc.mp hb
              dsimp only at hab
              omega
          rw [hinj]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (borelWeight_nonneg _)) (borelWeight_nonneg _))
          intro k₂ hk₂
          obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hk₂
          have hk₁' := Finset.mem_Icc.mp hk₁
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact le_trans hbij hsum_half
      linarith [show (8 : ℝ) / (M : ℝ) + 8 / (M : ℝ) = 16 / (M : ℝ) by ring]
    -- Bound `tailKernel N d s`.
    have htk := tailKernel_le_stirling_exp hd1 hdN2 hs2 hs'.2
    have hNsq_le : (N : ℝ) ^ 2 / ((M : ℝ) * ((M - 1 : ℕ) : ℝ)) ≤ 4 := by
      have hM_ge : (3 / 4 : ℝ) * (N : ℝ) ≤ (M : ℝ) := by
        have : 3 * N ≤ 4 * M := by omega
        have h : 3 * (N : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast this
        linarith
      have hM1_ge : (1 / 2 : ℝ) * (N : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by
        have : N ≤ 2 * (M - 1) := by omega
        have h : (N : ℝ) ≤ 2 * ((M - 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hM1pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hexp_tail : Real.exp (-((d : ℝ) / (N : ℝ)) ^ 2 * (s : ℝ) / 2) ≤
        Real.exp (-((d : ℝ) ^ 2 / (N : ℝ)) / 8) := by
      apply Real.exp_le_exp.mpr
      have hM_ge : (N : ℝ) / 2 ≤ (M : ℝ) := by
        have : N ≤ 2 * M := by omega
        have h : (N : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast this
        linarith
      have hs_ge : (N : ℝ) / 4 ≤ (s : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hs_ge (sq_nonneg ((d : ℝ) / (N : ℝ)))
      have hlhs : ((d : ℝ) / (N : ℝ)) ^ 2 * ((N : ℝ) / 4) = ((d : ℝ) ^ 2 / (N : ℝ)) / 4 := by
        field_simp [hNpos.ne']
      linarith
    have htk_bound : tailKernel N d s ≤
        (4 * Real.exp 1) * (Real.sqrt (M : ℝ) / Real.sqrt ((max (M - s) 1 : ℕ) : ℝ)) *
          Real.exp (-((d : ℝ) ^ 2 / (N : ℝ)) / 8) := by
      refine le_trans htk ?_
      rw [Real.sqrt_div hMpos.le]
      have hM1pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : ((N : ℝ) ^ 2 / ((M : ℝ) * ((M - 1 : ℕ) : ℝ))) * Real.exp 1 *
            (Real.sqrt (M : ℝ) / Real.sqrt ((max (M - s) 1 : ℕ) : ℝ)) ≤
          (4 * Real.exp 1) * (Real.sqrt (M : ℝ) / Real.sqrt ((max (M - s) 1 : ℕ) : ℝ)) := by
        gcongr
      exact mul_le_mul h1 hexp_tail (Real.exp_nonneg _) (by positivity)
    have htk_nn : 0 ≤ tailKernel N d s := by unfold tailKernel; positivity
    calc ((N : ℝ) / (2 * (w : ℝ))) *
          ∑ k₁ ∈ Finset.Icc 1 (s - 1),
            jointTreeProb N d k₁ (s - k₁) * sfpTreeHitProb N w K₂ k₁ (s - k₁)
        ≤ ((N : ℝ) / (2 * (w : ℝ))) *
          ∑ k₁ ∈ Finset.Icc 1 (s - 1),
            (((w + K₂ : ℕ) : ℝ) / (N : ℝ)) * tailKernel N d s *
              (((min k₁ (s - k₁) : ℕ) : ℝ) * borelWeight k₁ * borelWeight (s - k₁)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = (((w + K₂ : ℕ) : ℝ) / (2 * (w : ℝ))) * tailKernel N d s *
          ∑ k₁ ∈ Finset.Icc 1 (s - 1),
            (((min k₁ (s - k₁) : ℕ) : ℝ) * borelWeight k₁ * borelWeight (s - k₁)) := by
          rw [← Finset.mul_sum]; field_simp [hNpos.ne', hwpos.ne']
      _ ≤ (((w + K₂ : ℕ) : ℝ) / (2 * (w : ℝ))) * tailKernel N d s * (16 / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hbw_sum (by positivity)
      _ ≤ (((w + K₂ : ℕ) : ℝ) / (2 * (w : ℝ))) *
          ((4 * Real.exp 1) * (Real.sqrt (M : ℝ) / Real.sqrt ((max (M - s) 1 : ℕ) : ℝ)) *
            Real.exp (-((d : ℝ) ^ 2 / (N : ℝ)) / 8)) * (16 / (M : ℝ)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htk_bound (by positivity)) (by positivity)
      _ = (((w + K₂ : ℕ) : ℝ) / (w : ℝ)) * (32 * Real.exp 1) *
          (1 / Real.sqrt (M : ℝ)) * (1 / Real.sqrt ((max (M - s) 1 : ℕ) : ℝ)) *
          Real.exp (-((d : ℝ) ^ 2 / (N : ℝ)) / 8) := by
          have hsqM_ne : Real.sqrt (M : ℝ) ≠ 0 := by positivity
          have hsq_max_ne : Real.sqrt ((max (M - s) 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hsq_div : Real.sqrt (M : ℝ) / (M : ℝ) = 1 / Real.sqrt (M : ℝ) := by
            rw [div_eq_div_iff hMpos.ne' hsqM_ne, Real.mul_self_sqrt hMpos.le, one_mul]
          calc _ = (((w + K₂ : ℕ) : ℝ) / (w : ℝ)) * (32 * Real.exp 1) *
                (Real.sqrt (M : ℝ) / (M : ℝ)) * (1 / Real.sqrt ((max (M - s) 1 : ℕ) : ℝ)) *
                Real.exp (-((d : ℝ) ^ 2 / (N : ℝ)) / 8) := by ring
            _ = _ := by rw [hsq_div]
  -- Sum over `s ∈ Icc (M / 2 + 1) M` and bound `∑ 1 / √(max (M - s) 1) ≤ 3 √M`.
  have hsum_inv_max :
      ∑ s ∈ Finset.Icc (M / 2 + 1) M, (1 / Real.sqrt ((max (M - s) 1 : ℕ) : ℝ)) ≤
        3 * Real.sqrt (M : ℝ) := by
    have hbij : ∑ s ∈ Finset.Icc (M / 2 + 1) M, (1 / Real.sqrt ((max (M - s) 1 : ℕ) : ℝ)) ≤
        ∑ m ∈ Finset.range (M + 1), (1 / Real.sqrt ((max m 1 : ℕ) : ℝ)) := by
      have himg : ∑ s ∈ Finset.Icc (M / 2 + 1) M, (1 / Real.sqrt ((max (M - s) 1 : ℕ) : ℝ)) =
          ∑ m ∈ (Finset.Icc (M / 2 + 1) M).image (fun s => M - s),
            (1 / Real.sqrt ((max m 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_image]
        intro a ha b hb hab
        have ha' := Finset.mem_Icc.mp ha
        have hb' := Finset.mem_Icc.mp hb
        dsimp only at hab
        omega
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro m hm
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hm
      have hs' := Finset.mem_Icc.mp hs
      exact Finset.mem_range.mpr (by omega)
    refine le_trans hbij ?_
    have h0mem : 0 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h0mem]
    have herase : (Finset.range (M + 1)).erase 0 = Finset.Icc 1 M := by
      ext m; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
    rw [herase]
    have h0val : (1 / Real.sqrt ((max 0 1 : ℕ) : ℝ)) = 1 := by simp
    have hpos_eq : ∑ m ∈ Finset.Icc 1 M, (1 / Real.sqrt ((max m 1 : ℕ) : ℝ)) =
        ∑ m ∈ Finset.Icc 1 M, (1 / Real.sqrt (m : ℝ)) := by
      refine Finset.sum_congr rfl (fun m hm => ?_)
      rw [Nat.max_eq_left (Finset.mem_Icc.mp hm).1]
    rw [h0val, hpos_eq]
    have h1le : (1 : ℝ) ≤ Real.sqrt (M : ℝ) :=
      (Real.le_sqrt (by norm_num) hMpos.le).mpr (by exact_mod_cast (show 1 ≤ M by omega))
    linarith [sum_inv_sqrt_le M]
  rw [Finset.mul_sum]
  calc ∑ s ∈ Finset.Icc (M / 2 + 1) M,
          ((N : ℝ) / (2 * (w : ℝ))) *
            ∑ k₁ ∈ Finset.Icc 1 (s - 1),
              jointTreeProb N d k₁ (s - k₁) * sfpTreeHitProb N w K₂ k₁ (s - k₁)
      ≤ ∑ s ∈ Finset.Icc (M / 2 + 1) M,
          ((((w + K₂ : ℕ) : ℝ) / (w : ℝ)) * (32 * Real.exp 1) *
            (1 / Real.sqrt (M : ℝ)) * (1 / Real.sqrt ((max (M - s) 1 : ℕ) : ℝ)) *
            Real.exp (-((d : ℝ) ^ 2 / (N : ℝ)) / 8)) :=
        Finset.sum_le_sum hslice
    _ = (((w + K₂ : ℕ) : ℝ) / (w : ℝ)) * (32 * Real.exp 1) *
          (1 / Real.sqrt (M : ℝ)) * Real.exp (-((d : ℝ) ^ 2 / (N : ℝ)) / 8) *
          ∑ s ∈ Finset.Icc (M / 2 + 1) M, (1 / Real.sqrt ((max (M - s) 1 : ℕ) : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s _ => by ring)
    _ ≤ (((w + K₂ : ℕ) : ℝ) / (w : ℝ)) * (32 * Real.exp 1) *
          (1 / Real.sqrt (M : ℝ)) * Real.exp (-((d : ℝ) ^ 2 / (N : ℝ)) / 8) *
          (3 * Real.sqrt (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_inv_max (by positivity)
    _ = 96 * Real.exp 1 * (((w + K₂ : ℕ) : ℝ) / (w : ℝ)) *
          Real.exp (-((d : ℝ) ^ 2 / (N : ℝ)) / 8) := by
        have hsqM_ne : Real.sqrt (M : ℝ) ≠ 0 := by positivity
        field_simp [hsqM_ne]; ring
    _ ≤ 200 * Real.exp 1 * (((w + K₂ : ℕ) : ℝ) / (w : ℝ)) *
          Real.exp (-((d : ℝ) ^ 2 / (N : ℝ)) / 8) := by
        have hnn : 0 ≤ Real.exp 1 * (((w + K₂ : ℕ) : ℝ) / (w : ℝ)) *
            Real.exp (-((d : ℝ) ^ 2 / (N : ℝ)) / 8) := by positivity
        nlinarith

end
end VowParallelCollision
