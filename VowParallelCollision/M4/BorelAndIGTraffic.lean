/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import VowParallelCollision.Defs
public import VowParallelCollision.M1.CayleyForest
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Borel`(1-θ)` & Step-1 DP Basin Moments, Inverse-Gaussian `IG(1, c₁²)` Traffic, and `χ²₁` Limit

Proves all parts of Theorem 7 (`borel_inverse_gaussian_slot_traffic_and_chi2_tside`), and exports
`igDensity` integrability and moment lemmas for Theorem 8.
-/

@[expose] public section

namespace VowParallelCollision

open scoped BigOperators Classical Topology
open Filter MeasureTheory Set
noncomputable section

/-! ### Part 1: Elementary exponential/factorial bounds and tree function `T(x) = x exp(T(x))` -/

private lemma pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / (n.factorial : ℝ) ≤ Real.exp x := by
  have hsum : HasSum (fun k : ℕ => x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  exact le_hasSum hsum n (fun k _ => by positivity)

private lemma abelTerm_div_factorial_le (m n : ℕ) :
    ((abelTerm n m : ℕ) : ℝ) / (n.factorial : ℝ) ≤ Real.exp (m : ℝ) * Real.exp (n : ℝ) := by
  rw [← Real.exp_add]
  have hle : ((abelTerm n m : ℕ) : ℝ) ≤ ((m : ℝ) + (n : ℝ)) ^ n := by
    unfold abelTerm
    split_ifs with hn
    · subst hn; simp
    · push_cast
      cases n with
      | zero => exact absurd rfl hn
      | succ k =>
        have h1 : (m : ℝ) ≤ (m : ℝ) + ((k + 1 : ℕ) : ℝ) := by
          have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith
        have h2 : 0 ≤ ((m : ℝ) + ((k + 1 : ℕ) : ℝ)) ^ k := by positivity
        calc (m : ℝ) * ((m : ℝ) + ((k + 1 : ℕ) : ℝ)) ^ k
            ≤ ((m : ℝ) + ((k + 1 : ℕ) : ℝ)) * ((m : ℝ) + ((k + 1 : ℕ) : ℝ)) ^ k :=
              mul_le_mul_of_nonneg_right h1 h2
          _ = ((m : ℝ) + ((k + 1 : ℕ) : ℝ)) ^ (k + 1) := by rw [pow_succ']
  calc ((abelTerm n m : ℕ) : ℝ) / (n.factorial : ℝ)
      ≤ ((m : ℝ) + (n : ℝ)) ^ n / (n.factorial : ℝ) :=
        div_le_div_of_nonneg_right hle (by positivity)
    _ ≤ Real.exp ((m : ℝ) + (n : ℝ)) := pow_div_factorial_le_exp (by positivity) n

private def treeCoeff (k : ℕ) : ℝ :=
  if k = 0 then 0 else ((k : ℝ) ^ (k - 1)) / (k.factorial : ℝ)

private def treeFun (x : ℝ) : ℝ := ∑' k : ℕ, treeCoeff k * x ^ k

private def abelSeries (m : ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, (((abelTerm n m : ℕ) : ℝ) / (n.factorial : ℝ)) * x ^ n

private lemma treeCoeff_eq_abelTerm_one {k : ℕ} (hk : 1 ≤ k) :
    treeCoeff k = ((abelTerm (k - 1) 1 : ℕ) : ℝ) / ((k - 1).factorial : ℝ) := by
  cases k with
  | zero => omega
  | succ n =>
    unfold treeCoeff abelTerm
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, one_mul, Nat.cast_pow,
        Nat.cast_add, Nat.cast_one]
      have hfac : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ (m + 1)
      have hpos : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfac_ne : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
      rw [hfac, show (1 : ℝ) + ((m : ℝ) + 1) = ((m + 2 : ℕ) : ℝ) by push_cast; ring]
      rw [pow_succ']
      have hcast : ((m : ℝ) + 1 + 1) = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      field_simp [hpos, hfac_ne]

private lemma summable_norm_abelSeries {x : ℝ} (hx : |x| < Real.exp (-1)) (m : ℕ) :
    Summable (fun n : ℕ => ‖(((abelTerm n m : ℕ) : ℝ) / (n.factorial : ℝ)) * x ^ n‖) := by
  have hr_lt : Real.exp 1 * |x| < 1 := by
    have h1 := mul_lt_mul_of_pos_left hx (Real.exp_pos 1)
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
  have hr_nn : 0 ≤ Real.exp 1 * |x| := by positivity
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left (Real.exp (m : ℝ)))
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (by positivity)]
  have h1 := abelTerm_div_factorial_le m n
  have hexp_n : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_n] at h1
  calc (((abelTerm n m : ℕ) : ℝ) / (n.factorial : ℝ)) * |x| ^ n
      ≤ (Real.exp (m : ℝ) * (Real.exp 1) ^ n) * |x| ^ n :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = Real.exp (m : ℝ) * (Real.exp 1 * |x|) ^ n := by rw [mul_pow]; ring

private lemma summable_abelSeries {x : ℝ} (hx : |x| < Real.exp (-1)) (m : ℕ) :
    Summable (fun n : ℕ => (((abelTerm n m : ℕ) : ℝ) / (n.factorial : ℝ)) * x ^ n) :=
  (summable_norm_abelSeries hx m).of_norm

private lemma abelSeries_zero (x : ℝ) : abelSeries 0 x = 1 := by
  unfold abelSeries
  rw [tsum_eq_single 0]
  · simp [abelTerm]
  · intro n hn; simp [abelTerm, hn]

private lemma abelSeries_mul {x : ℝ} (hx : |x| < Real.exp (-1)) (a b : ℕ) :
    abelSeries a x * abelSeries b x = abelSeries (a + b) x := by
  unfold abelSeries
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (summable_norm_abelSeries hx a) (summable_norm_abelSeries hx b)]
  refine tsum_congr fun n => ?_
  have habel := abel_binomial_identity n a b
  have habel_r :
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * ((abelTerm j a : ℕ) : ℝ) * ((abelTerm (n - j) b : ℕ) : ℝ) =
      ((abelTerm n (a + b) : ℕ) : ℝ) := by exact_mod_cast habel
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := by positivity
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (((abelTerm j a : ℕ) : ℝ) / (j.factorial : ℝ) * x ^ j) *
      (((abelTerm (n - j) b : ℕ) : ℝ) / ((n - j).factorial : ℝ) * x ^ (n - j)) =
      ((n.choose j : ℝ) * ((abelTerm j a : ℕ) : ℝ) * ((abelTerm (n - j) b : ℕ) : ℝ)) /
        (n.factorial : ℝ) * x ^ n := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
    have hpow : x ^ j * x ^ (n - j) = x ^ n := by rw [← pow_add, Nat.add_sub_of_le hjn]
    have hjf : (j.factorial : ℝ) ≠ 0 := by positivity
    have hnjf : ((n - j).factorial : ℝ) ≠ 0 := by positivity
    rw [← hch]
    calc (((abelTerm j a : ℕ) : ℝ) / (j.factorial : ℝ) * x ^ j) *
          (((abelTerm (n - j) b : ℕ) : ℝ) / ((n - j).factorial : ℝ) * x ^ (n - j))
        = (((abelTerm j a : ℕ) : ℝ) * ((abelTerm (n - j) b : ℕ) : ℝ)) /
            ((j.factorial : ℝ) * ((n - j).factorial : ℝ)) * (x ^ j * x ^ (n - j)) := by ring
      _ = ((n.choose j : ℝ) * ((abelTerm j a : ℕ) : ℝ) * ((abelTerm (n - j) b : ℕ) : ℝ)) /
            ((n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ)) * x ^ n := by
          rw [hpow]
          by_cases hc0 : (n.choose j : ℝ) = 0
          · exfalso
            have : 0 < n.choose j := Nat.choose_pos hjn
            linarith [show (0 : ℝ) < (n.choose j : ℝ) by exact_mod_cast this]
          · field_simp [hjf, hnjf, hc0]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_div, habel_r]

private lemma abelSeries_pow {x : ℝ} (hx : |x| < Real.exp (-1)) (m : ℕ) :
    (abelSeries 1 x) ^ m = abelSeries m x := by
  induction m with
  | zero => simp [abelSeries_zero]
  | succ m ih => rw [pow_succ, ih, abelSeries_mul hx]

private lemma treeFun_eq_mul_abelSeries_one {x : ℝ} (hx : |x| < Real.exp (-1)) :
    treeFun x = x * abelSeries 1 x := by
  unfold treeFun abelSeries
  rw [← tsum_mul_left]
  have hsum_tree : Summable (fun k : ℕ => treeCoeff k * x ^ k) := by
    rw [← summable_nat_add_iff 1]
    have h1 := (summable_abelSeries hx 1).mul_left x
    refine h1.congr fun n => ?_
    rw [treeCoeff_eq_abelTerm_one (by omega : 1 ≤ n + 1)]
    simp [pow_succ]; ring
  rw [hsum_tree.tsum_eq_zero_add]
  have h0 : treeCoeff 0 * x ^ 0 = 0 := by simp [treeCoeff]
  rw [h0, zero_add]
  refine tsum_congr fun n => ?_
  rw [treeCoeff_eq_abelTerm_one (by omega : 1 ≤ n + 1)]
  simp only [Nat.add_sub_cancel]
  rw [pow_succ]; ring

private lemma sum_choose_abelTerm_layer (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1), k.choose m * abelTerm (k - m) m = abelTerm k 1 := by
  cases k with
  | zero => simp [abelTerm]
  | succ n =>
    -- Split off `m = 0` (`abelTerm (n+1) 0 = 0`) and `m = n + 1` (`1`).
    rw [Finset.sum_range_succ']
    have hzero : (n + 1).choose 0 * abelTerm (n + 1 - 0) 0 = 0 := by simp [abelTerm]
    rw [hzero, add_zero, Finset.sum_range_succ]
    have hlast : (n + 1).choose (n + 1) * abelTerm (n + 1 - (n + 1)) (n + 1) = 1 := by
      simp [abelTerm]
    rw [hlast]
    have hterm : ∀ j ∈ Finset.range n,
        (n + 1).choose (j + 1) * abelTerm (n - j) (j + 1) =
        n.choose j * (n + 1) ^ (n - j) := by
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      have hne : n - j ≠ 0 := by omega
      unfold abelTerm
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
      have hsum_eq : j + 1 + (n - j) = n + 1 := by omega
      rw [hsum_eq]
      have habs := Nat.add_one_mul_choose_eq n j
      have h1 : (n + 1).choose (j + 1) * ((j + 1) * (n + 1) ^ (n - j - 1)) =
          ((n + 1).choose (j + 1) * (j + 1)) * (n + 1) ^ (n - j - 1) := by ring
      rw [h1, ← habs]
      have hpow : (n + 1) * (n + 1) ^ (n - j - 1) = (n + 1) ^ (n - j) := by
        rw [← pow_succ']; congr 1; omega
      calc (n + 1) * n.choose j * (n + 1) ^ (n - j - 1)
          = n.choose j * ((n + 1) * (n + 1) ^ (n - j - 1)) := by ring
        _ = n.choose j * (n + 1) ^ (n - j) := by rw [hpow]
    have hsplit_eq : ∑ j ∈ Finset.range n, (n + 1).choose (j + 1) * abelTerm (n + 1 - (j + 1)) (j + 1) =
        ∑ j ∈ Finset.range n, n.choose j * (n + 1) ^ (n - j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simpa [Nat.succ_sub_succ_eq_sub] using hterm j hj
    rw [hsplit_eq]
    have hadd := add_pow (1 : ℕ) (n + 1) n
    rw [Finset.sum_range_succ] at hadd
    simp only [one_pow, one_mul, Nat.choose_self, Nat.sub_self, pow_zero] at hadd
    have hadd' : (∑ j ∈ Finset.range n, (n + 1) ^ (n - j) * n.choose j) + 1 = (n + 2) ^ n := by
      simpa [Nat.add_comm 1 (n + 1)] using hadd.symm
    have hcomm : ∑ j ∈ Finset.range n, n.choose j * (n + 1) ^ (n - j) =
        ∑ j ∈ Finset.range n, (n + 1) ^ (n - j) * n.choose j :=
      Finset.sum_congr rfl fun _ _ => Nat.mul_comm _ _
    rw [hcomm, hadd']
    unfold abelTerm
    simp only [Nat.succ_ne_zero, ↓reduceIte, one_mul, Nat.add_sub_cancel]
    congr 1; omega

/-- **Lambert-W functional equation for the tree function:**
`treeFun x = x * Real.exp (treeFun x)` for all `|x| < e⁻¹`. -/
private lemma treeFun_functional_eq {x : ℝ} (hx : |x| < Real.exp (-1)) :
    treeFun x = x * Real.exp (treeFun x) := by
  have hr_lt : Real.exp 1 * |x| < 1 := by
    have h1 := mul_lt_mul_of_pos_left hx (Real.exp_pos 1)
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
  have hr_nn : 0 ≤ Real.exp 1 * |x| := by positivity
  -- Show `Real.exp (treeFun x) = abelSeries 1 x`.
  have hexp_eq : Real.exp (treeFun x) = abelSeries 1 x := by
    have hsum_exp : Real.exp (treeFun x) = ∑' m : ℕ, (treeFun x) ^ m / (m.factorial : ℝ) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp (treeFun x)).tsum_eq.symm
    rw [hsum_exp]
    let g : ℕ × ℕ → ℝ := fun p =>
      (x ^ p.1 / (p.1.factorial : ℝ)) * (((abelTerm p.2 p.1 : ℕ) : ℝ) / (p.2.factorial : ℝ) * x ^ p.2)
    have hg_summable : Summable (fun p : ℕ × ℕ => ‖g p‖) := by
      let b1 : ℕ → ℝ := fun m => (Real.exp 1 * |x|) ^ m / (m.factorial : ℝ)
      let b2 : ℕ → ℝ := fun n => (Real.exp 1 * |x|) ^ n
      have hb1 : Summable b1 := (NormedSpace.expSeries_div_hasSum_exp (Real.exp 1 * |x|)).summable
      have hb2 : Summable b2 := summable_geometric_of_lt_one hr_nn hr_lt
      have hprod : Summable (fun p : ℕ × ℕ => b1 p.1 * b2 p.2) := hb1.mul_of_nonneg hb2
        (fun _ => by positivity) (fun _ => by positivity)
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ⟨m, n⟩ => ?_) hprod
      dsimp only [g, b1, b2]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_mul, abs_pow,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m.factorial : ℝ)),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((abelTerm n m : ℕ) : ℝ) / (n.factorial : ℝ))]
      have h1 := abelTerm_div_factorial_le m n
      have hexp_m : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by rw [← Real.exp_nat_mul, mul_one]
      have hexp_n : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by rw [← Real.exp_nat_mul, mul_one]
      rw [hexp_m, hexp_n] at h1
      calc |x| ^ m / (m.factorial : ℝ) * (((abelTerm n m : ℕ) : ℝ) / (n.factorial : ℝ) * |x| ^ n)
          ≤ |x| ^ m / (m.factorial : ℝ) * (((Real.exp 1) ^ m * (Real.exp 1) ^ n) * |x| ^ n) := by
            gcongr
        _ = (Real.exp 1 * |x|) ^ m / (m.factorial : ℝ) * (Real.exp 1 * |x|) ^ n := by
            rw [mul_pow, mul_pow]; ring
    have hstep1 : ∑' m : ℕ, (treeFun x) ^ m / (m.factorial : ℝ) = ∑' m : ℕ, ∑' n : ℕ, g (m, n) := by
      refine tsum_congr fun m => ?_
      rw [treeFun_eq_mul_abelSeries_one hx, mul_pow, abelSeries_pow hx m]
      unfold abelSeries
      rw [mul_div_right_comm, ← tsum_mul_left]
    rw [hstep1, ← hg_summable.of_norm.tsum_prod]
    -- Reindex `ℕ × ℕ` by `k = m + n` via `Equiv` to `Σ k : ℕ, Fin (k + 1)`.
    let e : (Σ k : ℕ, Fin (k + 1)) ≃ ℕ × ℕ :=
      { toFun := fun ⟨k, m⟩ => (m.val, k - m.val)
        invFun := fun ⟨m, n⟩ => ⟨m + n, ⟨m, by omega⟩⟩
        left_inv := fun ⟨k, m⟩ => by
          have hm : m.val ≤ k := Nat.lt_succ_iff.mp m.isLt
          have hadd : m.val + (k - m.val) = k := Nat.add_sub_of_le hm
          refine Sigma.ext hadd ?_
          exact (Fin.heq_ext_iff (congrArg (· + 1) hadd)).mpr rfl
        right_inv := fun ⟨m, n⟩ => by simp }
    have hg_e : Summable (fun c : Σ k : ℕ, Fin (k + 1) => g (e c)) :=
      hg_summable.of_norm.comp_injective e.injective
    rw [← Equiv.tsum_eq e g, hg_e.tsum_sigma]
    unfold abelSeries
    refine tsum_congr fun k => ?_
    rw [tsum_fintype]
    change ∑ m : Fin (k + 1),
      (x ^ m.val / (m.val.factorial : ℝ)) * (((abelTerm (k - m.val) m.val : ℕ) : ℝ) / ((k - m.val).factorial : ℝ) * x ^ (k - m.val)) = _
    rw [Fin.sum_univ_eq_sum_range (fun m =>
      (x ^ m / (m.factorial : ℝ)) * (((abelTerm (k - m) m : ℕ) : ℝ) / ((k - m).factorial : ℝ) * x ^ (k - m)))]
    have hlayer_r :
        ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * ((abelTerm (k - m) m : ℕ) : ℝ) =
        ((abelTerm k 1 : ℕ) : ℝ) := by exact_mod_cast sum_choose_abelTerm_layer k
    have hterm : ∀ m ∈ Finset.range (k + 1),
        (x ^ m / (m.factorial : ℝ)) * (((abelTerm (k - m) m : ℕ) : ℝ) / ((k - m).factorial : ℝ) * x ^ (k - m)) =
        ((k.choose m : ℝ) * ((abelTerm (k - m) m : ℕ) : ℝ)) / (k.factorial : ℝ) * x ^ k := by
      intro m hm
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hch : (k.choose m : ℝ) * (m.factorial : ℝ) * ((k - m).factorial : ℝ) = (k.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmk
      have hpow : x ^ m * x ^ (k - m) = x ^ k := by rw [← pow_add, Nat.add_sub_of_le hmk]
      have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
      have hkmf : ((k - m).factorial : ℝ) ≠ 0 := by positivity
      have hc0 : (k.choose m : ℝ) ≠ 0 := by
        have : 0 < k.choose m := Nat.choose_pos hmk
        exact (Nat.cast_pos.mpr this).ne'
      rw [← hch]
      calc (x ^ m / (m.factorial : ℝ)) * (((abelTerm (k - m) m : ℕ) : ℝ) / ((k - m).factorial : ℝ) * x ^ (k - m))
          = ((abelTerm (k - m) m : ℕ) : ℝ) / ((m.factorial : ℝ) * ((k - m).factorial : ℝ)) * (x ^ m * x ^ (k - m)) := by ring
        _ = ((k.choose m : ℝ) * ((abelTerm (k - m) m : ℕ) : ℝ)) /
              ((k.choose m : ℝ) * (m.factorial : ℝ) * ((k - m).factorial : ℝ)) * x ^ k := by
            rw [hpow]; field_simp [hmf, hkmf, hc0]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_div, hlayer_r]
  rw [hexp_eq, treeFun_eq_mul_abelSeries_one hx]

private lemma lam_mul_exp_neg_lt {lam : ℝ} (_h0 : 0 < lam) (h1 : lam < 1) :
    lam * Real.exp (-lam) < Real.exp (-1) := by
  have hlt : 1 - (1 - lam) < Real.exp (-(1 - lam)) := by
    have := Real.add_one_lt_exp (show -(1 - lam) ≠ 0 by linarith)
    linarith
  have h2 : lam < Real.exp (lam - 1) := by convert hlt using 1 <;> ring
  have h3 := mul_lt_mul_of_pos_right h2 (Real.exp_pos (-lam))
  rwa [← Real.exp_add, show lam - 1 + -lam = -1 by ring] at h3

private lemma treeFun_at_lam_exp_neg {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    treeFun (lam * Real.exp (-lam)) = lam := by
  let x₀ := lam * Real.exp (-lam)
  have hx₀_pos : 0 < x₀ := by positivity
  have hx₀_lt : x₀ < Real.exp (-1) := lam_mul_exp_neg_lt h0 h1
  let r := (x₀ + Real.exp (-1)) / 2
  have hr_gt : x₀ < r := by dsimp only [r]; linarith
  have hr_lt : r < Real.exp (-1) := by dsimp only [r]; linarith
  have hcont : ContinuousOn treeFun (Set.Icc 0 x₀) := by
    have hcont_r : ContinuousOn treeFun (Set.Ioo (-r) r) := by
      have hq_lt : Real.exp 1 * r < 1 := by
        have := mul_lt_mul_of_pos_left hr_lt (Real.exp_pos 1)
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      have hq_nn : 0 ≤ Real.exp 1 * r := by positivity
      have hu : Summable (fun k : ℕ => (Real.exp 1 * r) ^ k) :=
        summable_geometric_of_lt_one hq_nn hq_lt
      have hbound : ∀ k : ℕ, ∀ y ∈ Set.Ioo (-r) r, ‖treeCoeff k * y ^ k‖ ≤ (Real.exp 1 * r) ^ k := by
        intro k y hy
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        have hyr : |y| ≤ r := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
        cases k with
        | zero => simp [treeCoeff]
        | succ m =>
          have htc_nn : 0 ≤ treeCoeff (m + 1) := by unfold treeCoeff; positivity
          rw [abs_of_nonneg htc_nn]
          have hle1 : treeCoeff (m + 1) ≤ (Real.exp 1) ^ (m + 1) := by
            unfold treeCoeff
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            have h1 : ((m + 1 : ℕ) : ℝ) ^ m ≤ ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by
              rw [pow_succ']
              have hge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
              nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)) m]
            calc ((m + 1 : ℕ) : ℝ) ^ m / ((m + 1).factorial : ℝ)
                ≤ ((m + 1 : ℕ) : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) := by gcongr
              _ ≤ Real.exp ((m + 1 : ℕ) : ℝ) := pow_div_factorial_le_exp (by positivity) (m + 1)
              _ = (Real.exp 1) ^ (m + 1) := by rw [← Real.exp_nat_mul, mul_one]
          calc treeCoeff (m + 1) * |y| ^ (m + 1)
              ≤ (Real.exp 1) ^ (m + 1) * r ^ (m + 1) := by gcongr
            _ = (Real.exp 1 * r) ^ (m + 1) := (mul_pow _ _ _).symm
      exact continuousOn_tsum (fun k => (continuous_const.mul (continuous_pow k)).continuousOn) hu hbound
    exact hcont_r.mono fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hT0 : treeFun 0 = 0 := by
    unfold treeFun
    have h0' : (fun k : ℕ => treeCoeff k * (0 : ℝ) ^ k) = fun _ => 0 := by
      funext k; cases k <;> simp [treeCoeff]
    rw [h0', tsum_zero]
  have hT_le_one : treeFun x₀ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hmem : (1 : ℝ) ∈ Set.Icc (treeFun 0) (treeFun x₀) := ⟨by linarith, hgt.le⟩
    obtain ⟨c, hcIcc, hTc⟩ := intermediate_value_Icc hx₀_pos.le hcont hmem
    have hc_lt : |c| < Real.exp (-1) := by
      rw [abs_of_nonneg hcIcc.1]; linarith [hcIcc.2]
    have hfe := treeFun_functional_eq hc_lt
    rw [hTc] at hfe
    have hc_eq : c = Real.exp (-1) := by
      have h1 := congrArg (fun t => t * Real.exp (-1)) hfe
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, one_mul] at h1
      exact h1.symm
    linarith [hcIcc.2]
  have hT_nonneg : 0 ≤ treeFun x₀ := by
    unfold treeFun
    exact tsum_nonneg fun k => by
      cases k with
      | zero => simp [treeCoeff]
      | succ m => unfold treeCoeff; positivity
  have hfe := treeFun_functional_eq (show |x₀| < Real.exp (-1) by rwa [abs_of_pos hx₀_pos])
  -- Both `lam` and `treeFun x₀` lie in `[0, 1]` and satisfy `y * exp (-y) = x₀`.
  have hphi_eq : treeFun x₀ * Real.exp (-treeFun x₀) = lam * Real.exp (-lam) := by
    have h1 := congrArg (fun t => t * Real.exp (-treeFun x₀)) hfe
    rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h1
  have hstrict : StrictMonoOn (fun y : ℝ => y * Real.exp (-y)) (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ ?_
    · exact (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
    · intro y hy
      rw [interior_Icc] at hy
      have hd : HasDerivAt (fun t : ℝ => t * Real.exp (-t)) ((1 - y) * Real.exp (-y)) y := by
        have h1 := (hasDerivAt_id' y).mul ((hasDerivAt_id' y).neg.exp)
        exact h1.congr_deriv (by simp; ring)
      rw [hd.deriv]
      have : 0 < 1 - y := by linarith [hy.2]
      positivity
  exact hstrict.injOn ⟨hT_nonneg, hT_le_one⟩ ⟨h0.le, h1.le⟩ hphi_eq

/-! ### Part 2: Borel`(1-θ)` PGF, functional equation, and exact moments -/

lemma borelPMF_nonneg {θ : ℝ} (hθ1 : θ ≤ 1) (k : ℕ) : 0 ≤ borelPMF θ k := by
  unfold borelPMF
  split_ifs
  · exact le_rfl
  · have : 0 ≤ 1 - θ := by linarith
    positivity

private lemma borelPGF_eq_treeFun {θ z : ℝ} (_hθ0 : 0 < θ) (hθ1 : θ < 1) :
    borelPGF θ z = treeFun ((1 - θ) * z * Real.exp (-(1 - θ))) / (1 - θ) := by
  unfold borelPGF treeFun
  have hlam_ne : 1 - θ ≠ 0 := by linarith
  rw [← tsum_div_const]
  refine tsum_congr fun k => ?_
  unfold borelPMF treeCoeff
  split_ifs with hk
  · simp
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    have hexp : (Real.exp (-(1 - θ))) ^ k = Real.exp (-(1 - θ) * (k : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hpow_lam : (1 - θ) ^ k = (1 - θ) * (1 - θ) ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ m => simp [pow_succ']
    rw [mul_pow, mul_pow, mul_pow, hexp, hpow_lam]
    field_simp [hlam_ne]

lemma summable_borelPMF_mul_pow {θ z : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (p : ℕ) :
    Summable (fun k : ℕ => (k : ℝ) ^ p * borelPMF θ k * z ^ k) := by
  set lam := 1 - θ
  have hlam0 : 0 < lam := by linarith
  have hlam1 : lam < 1 := by linarith
  set r := lam * Real.exp (1 - lam)
  have hr_lt : r < 1 := by
    have h := lam_mul_exp_neg_lt hlam0 hlam1
    have h1 := mul_lt_mul_of_pos_left h (Real.exp_pos 1)
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero, ← mul_assoc, mul_comm (Real.exp 1) lam,
      mul_assoc, ← Real.exp_add, show (1 : ℝ) + -lam = 1 - lam by ring] at h1
  have hr_nn : 0 ≤ r := by positivity
  -- Use `k^p * r^k` summability via comparison with `r^(k/2)` or ratio test:
  -- Actually `k^p ≤ p! / c^p * exp(c * k)` for `c = -log r / 2 > 0`!
  have hr_pos : 0 < r := by positivity
  let c := -Real.log r / 2
  have hc_pos : 0 < c := by
    have : Real.log r < 0 := Real.log_neg hr_pos hr_lt
    dsimp only [c]; linarith
  have hrc_lt : r * Real.exp c < 1 := by
    have hlog : Real.log (r * Real.exp c) = Real.log r + c := by
      rw [Real.log_mul hr_pos.ne' (Real.exp_pos c).ne', Real.log_exp]
    have hneg : Real.log (r * Real.exp c) < 0 := by
      rw [hlog]; dsimp only [c]; linarith [Real.log_neg hr_pos hr_lt]
    have hlt0 : r * Real.exp c < Real.exp 0 := (Real.log_lt_iff_lt_exp (by positivity)).mp hneg
    rwa [Real.exp_zero] at hlt0
  have hdom : Summable (fun k : ℕ => ((p.factorial : ℝ) / (lam * c ^ p)) * (r * Real.exp c) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) hrc_lt).mul_left _
  refine Summable.of_nonneg_of_le (fun k => by have := borelPMF_nonneg hθ1.le k; positivity) (fun k => ?_) hdom
  cases k with
  | zero => simp [borelPMF]; positivity
  | succ m =>
    have hzk : z ^ (m + 1) ≤ 1 := pow_le_one₀ hz0 hz1
    have hbp : borelPMF θ (m + 1) ≤ r ^ (m + 1) / lam := by
      unfold borelPMF
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hfac := pow_div_factorial_le_exp (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)) (m + 1)
      have hkm : ((m + 1 : ℕ) : ℝ) ^ m ≤ ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by
        rw [pow_succ']
        have hge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)) m]
      have h1 : Real.exp (-lam * ((m + 1 : ℕ) : ℝ)) * (lam * ((m + 1 : ℕ) : ℝ)) ^ m / ((m + 1).factorial : ℝ) ≤
          Real.exp (-lam * ((m + 1 : ℕ) : ℝ)) * lam ^ m * Real.exp ((m + 1 : ℕ) : ℝ) := by
        rw [mul_pow]
        have h2 : ((m + 1 : ℕ) : ℝ) ^ m / ((m + 1).factorial : ℝ) ≤ Real.exp ((m + 1 : ℕ) : ℝ) :=
          le_trans (div_le_div_of_nonneg_right hkm (by positivity)) hfac
        calc Real.exp (-lam * ((m + 1 : ℕ) : ℝ)) * (lam ^ m * ((m + 1 : ℕ) : ℝ) ^ m) / ((m + 1).factorial : ℝ)
            = Real.exp (-lam * ((m + 1 : ℕ) : ℝ)) * lam ^ m * (((m + 1 : ℕ) : ℝ) ^ m / ((m + 1).factorial : ℝ)) := by ring
          _ ≤ Real.exp (-lam * ((m + 1 : ℕ) : ℝ)) * lam ^ m * Real.exp ((m + 1 : ℕ) : ℝ) := by gcongr
      refine le_trans h1 (le_of_eq ?_)
      have hexp_comb : Real.exp (-lam * ((m + 1 : ℕ) : ℝ)) * Real.exp ((m + 1 : ℕ) : ℝ) =
          (Real.exp (1 - lam)) ^ (m + 1) := by
        rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
      calc Real.exp (-lam * ((m + 1 : ℕ) : ℝ)) * lam ^ m * Real.exp ((m + 1 : ℕ) : ℝ)
          = lam ^ m * (Real.exp (-lam * ((m + 1 : ℕ) : ℝ)) * Real.exp ((m + 1 : ℕ) : ℝ)) := by ring
        _ = lam ^ m * (Real.exp (1 - lam)) ^ (m + 1) := by rw [hexp_comb]
        _ = (lam * Real.exp (1 - lam)) ^ (m + 1) / lam := by
            rw [mul_pow, pow_succ']; field_simp [hlam0.ne']; ring
    have hkp : (((m + 1 : ℕ) : ℝ) ^ p) ≤ ((p.factorial : ℝ) / c ^ p) * (Real.exp c) ^ (m + 1) := by
      have hck := pow_div_factorial_le_exp (by positivity : (0 : ℝ) ≤ c * ((m + 1 : ℕ) : ℝ)) p
      rw [mul_pow, div_le_iff₀ (by positivity)] at hck
      have hexp_k : Real.exp (c * ((m + 1 : ℕ) : ℝ)) = (Real.exp c) ^ (m + 1) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hexp_k] at hck
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have hbm := borelPMF_nonneg hθ1.le (m + 1)
    calc ((m + 1 : ℕ) : ℝ) ^ p * borelPMF θ (m + 1) * z ^ (m + 1)
        ≤ ((m + 1 : ℕ) : ℝ) ^ p * borelPMF θ (m + 1) * 1 := by gcongr
      _ = ((m + 1 : ℕ) : ℝ) ^ p * borelPMF θ (m + 1) := mul_one _
      _ ≤ (((p.factorial : ℝ) / c ^ p) * (Real.exp c) ^ (m + 1)) * (r ^ (m + 1) / lam) := by
          exact mul_le_mul hkp hbp hbm (by positivity)
      _ = ((p.factorial : ℝ) / (lam * c ^ p)) * (r * Real.exp c) ^ (m + 1) := by
          dsimp only [r]; rw [mul_pow]; ring

lemma borelPGF_functional_eq {θ z : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    borelPGF θ z = z * Real.exp ((1 - θ) * (borelPGF θ z - 1)) := by
  have hlam0 : 0 < 1 - θ := by linarith
  have hlam1 : 1 - θ < 1 := by linarith
  set x := (1 - θ) * z * Real.exp (-(1 - θ))
  have hx_lt : |x| < Real.exp (-1) := by
    rw [abs_of_nonneg (by positivity)]
    calc (1 - θ) * z * Real.exp (-(1 - θ))
        ≤ (1 - θ) * 1 * Real.exp (-(1 - θ)) := by gcongr
      _ = (1 - θ) * Real.exp (-(1 - θ)) := by ring
      _ < Real.exp (-1) := lam_mul_exp_neg_lt hlam0 hlam1
  rw [borelPGF_eq_treeFun hθ0 hθ1]
  have hfe := treeFun_functional_eq hx_lt
  have hdiv := congrArg (fun t => t / (1 - θ)) hfe
  conv_lhs => rw [hdiv]
  have hlam_ne : 1 - θ ≠ 0 := hlam0.ne'
  have hexp_eq : Real.exp (-(1 - θ)) * Real.exp (treeFun x) =
      Real.exp ((1 - θ) * (treeFun x / (1 - θ) - 1)) := by
    rw [← Real.exp_add]; congr 1; field_simp [hlam_ne]; ring
  calc (1 - θ) * z * Real.exp (-(1 - θ)) * Real.exp (treeFun x) / (1 - θ)
      = z * (Real.exp (-(1 - θ)) * Real.exp (treeFun x)) := by field_simp [hlam_ne]
    _ = z * Real.exp ((1 - θ) * (treeFun x / (1 - θ) - 1)) := by rw [hexp_eq]

lemma tsum_borelPMF_eq_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (∑' k : ℕ, borelPMF θ k) = 1 := by
  have h1 : (∑' k : ℕ, borelPMF θ k) = borelPGF θ 1 := by
    unfold borelPGF; simp
  rw [h1, borelPGF_eq_treeFun hθ0 hθ1, mul_one,
    treeFun_at_lam_exp_neg (by linarith) (by linarith), div_self (by linarith)]

private lemma hasDerivAt_treeFun_and_deriv {x : ℝ} (hx : |x| < Real.exp (-1)) :
    HasDerivAt treeFun (∑' k : ℕ, ((k : ℝ) * treeCoeff k) * x ^ (k - 1)) x ∧
    HasDerivAt (fun y => ∑' k : ℕ, ((k : ℝ) * treeCoeff k) * y ^ (k - 1))
      (∑' k : ℕ, ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * treeCoeff k) * x ^ (k - 2)) x := by
  let r := (|x| + Real.exp (-1)) / 2
  have hxr : |x| < r := by dsimp only [r]; linarith
  have hr_lt : r < Real.exp (-1) := by dsimp only [r]; linarith
  have hr_pos : 0 < r := lt_of_le_of_lt (abs_nonneg x) hxr
  have hq_lt : Real.exp 1 * r < 1 := by
    have := mul_lt_mul_of_pos_left hr_lt (Real.exp_pos 1)
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
  have hq_pos : 0 < Real.exp 1 * r := by positivity
  -- Helper: `∑ k^p * (e * r)^k` is summable for any `p : ℕ`.
  have hsum_poly_geom : ∀ p : ℕ, Summable (fun k : ℕ => (k : ℝ) ^ p * (Real.exp 1 * r) ^ k) := by
    intro p
    let q := Real.exp 1 * r
    let c := -Real.log q / 2
    have hc_pos : 0 < c := by have := Real.log_neg hq_pos hq_lt; dsimp only [c]; linarith
    have hqc_lt : q * Real.exp c < 1 := by
      have hlog : Real.log (q * Real.exp c) = Real.log q + c := by
        rw [Real.log_mul hq_pos.ne' (Real.exp_pos c).ne', Real.log_exp]
      have hneg : Real.log (q * Real.exp c) < 0 := by
        rw [hlog]; dsimp only [c]; linarith [Real.log_neg hq_pos hq_lt]
      have hlt0 : q * Real.exp c < Real.exp 0 := (Real.log_lt_iff_lt_exp (by positivity)).mp hneg
      rwa [Real.exp_zero] at hlt0
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      ((summable_geometric_of_lt_one (by positivity) hqc_lt).mul_left ((p.factorial : ℝ) / c ^ p))
    have hck := pow_div_factorial_le_exp (by positivity : (0 : ℝ) ≤ c * (k : ℝ)) p
    rw [mul_pow, div_le_iff₀ (by positivity)] at hck
    have hexp_k : Real.exp (c * (k : ℝ)) = (Real.exp c) ^ k := by rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp_k] at hck
    have hkp : (k : ℝ) ^ p ≤ ((p.factorial : ℝ) / c ^ p) * (Real.exp c) ^ k := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    calc (k : ℝ) ^ p * q ^ k
        ≤ (((p.factorial : ℝ) / c ^ p) * (Real.exp c) ^ k) * q ^ k := by gcongr
      _ = ((p.factorial : ℝ) / c ^ p) * (q * Real.exp c) ^ k := by dsimp only [q]; rw [mul_pow]; ring
  have htc_le : ∀ k : ℕ, 0 ≤ treeCoeff k ∧ treeCoeff k ≤ (Real.exp 1) ^ k := by
    intro k
    cases k with
    | zero => simp [treeCoeff]
    | succ m =>
      unfold treeCoeff
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      refine ⟨by positivity, ?_⟩
      have h1 : ((m + 1 : ℕ) : ℝ) ^ m ≤ ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by
        rw [pow_succ']
        have hge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)) m]
      calc ((m + 1 : ℕ) : ℝ) ^ m / ((m + 1).factorial : ℝ)
          ≤ ((m + 1 : ℕ) : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) := by gcongr
        _ ≤ Real.exp ((m + 1 : ℕ) : ℝ) := pow_div_factorial_le_exp (by positivity) (m + 1)
        _ = (Real.exp 1) ^ (m + 1) := by rw [← Real.exp_nat_mul, mul_one]
  have hx_mem : x ∈ Set.Ioo (-r) r := abs_lt.mp hxr
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith, hr_pos⟩
  constructor
  · have hu : Summable (fun k : ℕ => ((k : ℝ) ^ 1 * (Real.exp 1 * r) ^ k) / r) :=
      (hsum_poly_geom 1).div_const r
    refine hasDerivAt_tsum_of_isPreconnected (g := fun k y => treeCoeff k * y ^ k)
      (g' := fun k y => ((k : ℝ) * treeCoeff k) * y ^ (k - 1))
      hu isOpen_Ioo isPreconnected_Ioo ?_ ?_ h0_mem ?_ hx_mem
    · intro k y _
      have hd := (hasDerivAt_pow k y).const_mul (treeCoeff k)
      exact hd.congr_deriv (by ring)
    · intro k y hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg k),
        abs_of_nonneg (htc_le k).1]
      cases k with
      | zero => simp [treeCoeff]
      | succ m =>
        have hyr : |y| ≤ r := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
        calc ((m + 1 : ℕ) : ℝ) * treeCoeff (m + 1) * |y| ^ m
            ≤ ((m + 1 : ℕ) : ℝ) * (Real.exp 1) ^ (m + 1) * r ^ m := by
              have := (htc_le (m + 1)).2; gcongr
          _ = (((m + 1 : ℕ) : ℝ) ^ 1 * (Real.exp 1 * r) ^ (m + 1)) / r := by
              rw [pow_one, mul_pow, pow_succ r m]; field_simp [hr_pos.ne']
    · have : (fun k : ℕ => treeCoeff k * (0 : ℝ) ^ k) = fun _ => 0 := by
        funext k; cases k <;> simp [treeCoeff]
      rw [this]; exact summable_zero
  · have hu : Summable (fun k : ℕ => ((k : ℝ) ^ 2 * (Real.exp 1 * r) ^ k) / r ^ 2) :=
      (hsum_poly_geom 2).div_const (r ^ 2)
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (k : ℕ) (y : ℝ) => ((k : ℝ) * treeCoeff k) * y ^ (k - 1))
      (g' := fun (k : ℕ) (y : ℝ) => ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * treeCoeff k) * y ^ (k - 2))
      hu isOpen_Ioo isPreconnected_Ioo ?_ ?_ h0_mem ?_ hx_mem
    · intro k y _
      have hd := (hasDerivAt_pow (k - 1) y).const_mul ((k : ℝ) * treeCoeff k)
      refine hd.congr_deriv ?_
      cases k with
      | zero => simp [treeCoeff]
      | succ m =>
        have hsub : m + 1 - 1 - 1 = m + 1 - 2 := by omega
        rw [hsub]; ring
    · intro k y hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow,
        abs_of_nonneg (Nat.cast_nonneg k), abs_of_nonneg (Nat.cast_nonneg (k - 1)),
        abs_of_nonneg (htc_le k).1]
      cases k with
      | zero => simp [treeCoeff]
      | succ m =>
        cases m with
        | zero => simp; positivity
        | succ l =>
          have hyr : |y| ≤ r := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
          have h1 : ((l + 1 : ℕ) : ℝ) ≤ ((l + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (l + 1)
          have htc_nn := (htc_le (l + 2)).1
          have htc_hi := (htc_le (l + 2)).2
          simp only [Nat.add_sub_cancel]
          calc ((l + 2 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ) * treeCoeff (l + 2) * |y| ^ l
              ≤ ((l + 2 : ℕ) : ℝ) * ((l + 2 : ℕ) : ℝ) * (Real.exp 1) ^ (l + 2) * r ^ l := by
                gcongr
            _ = (((l + 2 : ℕ) : ℝ) ^ 2 * (Real.exp 1 * r) ^ (l + 2)) / r ^ 2 := by
                rw [mul_pow, pow_succ r (l + 1), pow_succ r l]; field_simp [hr_pos.ne']
    · refine summable_of_ne_finset_zero (s := {1}) fun k hk => ?_
      have hk1 : k ≠ 1 := by simpa using hk
      cases k with
      | zero => simp [treeCoeff]
      | succ m =>
        cases m with
        | zero => exact absurd rfl hk1
        | succ l => simp

lemma tsum_mul_borelPMF_eq {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (∑' k : ℕ, (k : ℝ) * borelPMF θ k) = 1 / θ ∧
    (∑' k : ℕ, (k : ℝ) ^ 2 * borelPMF θ k) = 1 / θ ^ 3 := by
  set lam := 1 - θ
  have hlam0 : 0 < lam := by linarith
  have hlam1 : lam < 1 := by linarith
  set x₀ := lam * Real.exp (-lam)
  have hx₀_pos : 0 < x₀ := by positivity
  have hx₀_lt : |x₀| < Real.exp (-1) := by
    rw [abs_of_pos hx₀_pos]; exact lam_mul_exp_neg_lt hlam0 hlam1
  have hTx₀ : treeFun x₀ = lam := treeFun_at_lam_exp_neg hlam0 hlam1
  obtain ⟨hd1, hd2⟩ := hasDerivAt_treeFun_and_deriv hx₀_lt
  set T' := fun y : ℝ => ∑' k : ℕ, ((k : ℝ) * treeCoeff k) * y ^ (k - 1)
  set T'' := ∑' k : ℕ, ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * treeCoeff k) * x₀ ^ (k - 2)
  -- Local equality `treeFun y = y * exp (treeFun y)` on `Ioo (-e⁻¹) (e⁻¹)` gives derivative identities.
  have hloc : treeFun =ᶠ[𝓝 x₀] (fun y => y * Real.exp (treeFun y)) := by
    have hmem : Set.Ioo (-Real.exp (-1)) (Real.exp (-1)) ∈ 𝓝 x₀ :=
      isOpen_Ioo.mem_nhds (abs_lt.mp hx₀_lt)
    exact Filter.mem_of_superset hmem fun y hy => treeFun_functional_eq (abs_lt.mpr hy)
  have hd_rhs : HasDerivAt (fun y => y * Real.exp (treeFun y))
      (1 * Real.exp (treeFun x₀) + x₀ * (Real.exp (treeFun x₀) * T' x₀)) x₀ :=
    (hasDerivAt_id' x₀).mul (hd1.exp)
  have hd_eq1 : T' x₀ = Real.exp (treeFun x₀) + x₀ * Real.exp (treeFun x₀) * T' x₀ := by
    have h1 := hd1.congr_of_eventuallyEq hloc.symm
    have h2 := h1.unique hd_rhs
    linarith
  have hx₀_exp : x₀ * Real.exp lam = lam := by
    dsimp only [x₀]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hTx₀, hx₀_exp] at hd_eq1
  have hT'_val : T' x₀ = Real.exp lam / θ := by
    have : θ * T' x₀ = Real.exp lam := by dsimp only [lam] at hd_eq1; linarith
    exact (eq_div_iff hθ0.ne').mpr (by linarith)
  have hx₀T'_val : x₀ * T' x₀ = lam / θ := by
    rw [hT'_val, mul_div_assoc', hx₀_exp]
  -- Second derivative identity: on a neighborhood of `x₀`, `T' y * (1 - treeFun y) = exp (treeFun y)`.
  have hloc2 : (fun y => T' y * (1 - treeFun y)) =ᶠ[𝓝 x₀] (fun y => Real.exp (treeFun y)) := by
    have hmem : Set.Ioo (-Real.exp (-1)) (Real.exp (-1)) ∈ 𝓝 x₀ :=
      isOpen_Ioo.mem_nhds (abs_lt.mp hx₀_lt)
    refine Filter.mem_of_superset hmem fun y hy => ?_
    have hy_abs : |y| < Real.exp (-1) := abs_lt.mpr hy
    have hdy := (hasDerivAt_treeFun_and_deriv hy_abs).1
    have hloc_y : treeFun =ᶠ[𝓝 y] (fun z => z * Real.exp (treeFun z)) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hy) fun z hz => treeFun_functional_eq (abs_lt.mpr hz)
    have hd_y := (hdy.congr_of_eventuallyEq hloc_y.symm).unique ((hasDerivAt_id' y).mul hdy.exp)
    have hfe_y := treeFun_functional_eq hy_abs
    have h1 : y * (Real.exp (treeFun y) * T' y) = treeFun y * T' y := by rw [← mul_assoc, ← hfe_y]
    change T' y = 1 * Real.exp (treeFun y) + y * (Real.exp (treeFun y) * T' y) at hd_y
    rw [h1] at hd_y
    change T' y * (1 - treeFun y) = Real.exp (treeFun y)
    linarith [show T' y * (1 - treeFun y) = T' y - treeFun y * T' y by ring]
  have hd_lhs2 : HasDerivAt (fun y => T' y * (1 - treeFun y))
      (T'' * (1 - treeFun x₀) + T' x₀ * (-T' x₀)) x₀ :=
    hd2.mul (((hasDerivAt_const x₀ (1 : ℝ)).sub hd1).congr_deriv (by ring))
  have hd_rhs2 : HasDerivAt (fun y => Real.exp (treeFun y)) (Real.exp (treeFun x₀) * T' x₀) x₀ :=
    hd1.exp
  have hd_eq2 : T'' * (1 - treeFun x₀) + T' x₀ * (-T' x₀) = Real.exp (treeFun x₀) * T' x₀ :=
    (hd_lhs2.congr_of_eventuallyEq hloc2.symm).unique hd_rhs2
  rw [hTx₀, show 1 - lam = θ by dsimp only [lam]; ring] at hd_eq2
  have hx₀sqT'' : x₀ ^ 2 * T'' = (1 + θ) * lam ^ 2 / θ ^ 3 := by
    have h1 : T'' * θ = T' x₀ ^ 2 + Real.exp lam * T' x₀ := by linarith
    have h2 : T'' = (T' x₀ ^ 2 + Real.exp lam * T' x₀) / θ := (eq_div_iff hθ0.ne').mpr h1
    rw [h2, hT'_val]
    have hx2 : x₀ ^ 2 * (Real.exp lam) ^ 2 = lam ^ 2 := by
      rw [← mul_pow, hx₀_exp]
    calc x₀ ^ 2 * (((Real.exp lam / θ) ^ 2 + Real.exp lam * (Real.exp lam / θ)) / θ)
        = (x₀ ^ 2 * (Real.exp lam) ^ 2) * (1 + θ) / θ ^ 3 := by field_simp [hθ0.ne']
      _ = (1 + θ) * lam ^ 2 / θ ^ 3 := by rw [hx2]; ring
  -- Relate `x₀ * T' x₀` and `x₀^2 * T''` to `∑ k * borelPMF` and `∑ k^2 * borelPMF`.
  have hterm_eq : ∀ k : ℕ, treeCoeff k * x₀ ^ k = lam * borelPMF θ k := by
    intro k
    unfold treeCoeff borelPMF
    split_ifs with hk
    · simp
    · have hexp : (Real.exp (-lam)) ^ k = Real.exp (-lam * (k : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hpow_lam : lam ^ k = lam * lam ^ (k - 1) := by
        cases k with
        | zero => exact absurd rfl hk
        | succ m => simp [pow_succ']
      dsimp only [x₀]
      rw [mul_pow, hexp, hpow_lam, mul_pow]
      ring
  have hM1 : (∑' k : ℕ, (k : ℝ) * borelPMF θ k) = 1 / θ := by
    have h1 : x₀ * T' x₀ = lam * ∑' k : ℕ, (k : ℝ) * borelPMF θ k := by
      dsimp only [T']
      rw [← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      cases k with
      | zero => simp [borelPMF]
      | succ m =>
        have hpow : x₀ * x₀ ^ m = x₀ ^ (m + 1) := by rw [pow_succ']
        calc x₀ * (((m + 1 : ℕ) : ℝ) * treeCoeff (m + 1) * x₀ ^ m)
            = ((m + 1 : ℕ) : ℝ) * (treeCoeff (m + 1) * (x₀ * x₀ ^ m)) := by ring
          _ = ((m + 1 : ℕ) : ℝ) * (lam * borelPMF θ (m + 1)) := by rw [hpow, hterm_eq]
          _ = lam * (((m + 1 : ℕ) : ℝ) * borelPMF θ (m + 1)) := by ring
    rw [hx₀T'_val] at h1
    have hdiv := congrArg (fun t => t / lam) h1.symm
    rw [mul_div_cancel_left₀ _ hlam0.ne', div_div, mul_comm θ lam, ← div_div, div_self hlam0.ne'] at hdiv
    exact hdiv
  have hM2 : (∑' k : ℕ, (k : ℝ) ^ 2 * borelPMF θ k) = 1 / θ ^ 3 := by
    have hfact : x₀ ^ 2 * T'' = lam * ∑' k : ℕ, ((k : ℝ) ^ 2 - (k : ℝ)) * borelPMF θ k := by
      dsimp only [T'']
      rw [← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      cases k with
      | zero => simp [borelPMF]
      | succ m =>
        cases m with
        | zero => simp
        | succ l =>
          have hpow : x₀ ^ 2 * x₀ ^ l = x₀ ^ (l + 2) := by rw [← pow_add]; congr 1; omega
          have hsub : ((l + 2 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ) = ((l + 2 : ℕ) : ℝ) ^ 2 - ((l + 2 : ℕ) : ℝ) := by
            push_cast; ring
          calc x₀ ^ 2 * (((l + 2 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ) * treeCoeff (l + 2) * x₀ ^ l)
              = (((l + 2 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ)) * (treeCoeff (l + 2) * (x₀ ^ 2 * x₀ ^ l)) := by ring
            _ = (((l + 2 : ℕ) : ℝ) ^ 2 - ((l + 2 : ℕ) : ℝ)) * (lam * borelPMF θ (l + 2)) := by
                rw [hpow, hterm_eq, hsub]
            _ = lam * ((((l + 2 : ℕ) : ℝ) ^ 2 - ((l + 2 : ℕ) : ℝ)) * borelPMF θ (l + 2)) := by ring
    have hs2 : Summable (fun k : ℕ => (k : ℝ) ^ 2 * borelPMF θ k) := by
      simpa using summable_borelPMF_mul_pow hθ0 hθ1 zero_le_one le_rfl 2
    have hs1 : Summable (fun k : ℕ => (k : ℝ) * borelPMF θ k) := by
      simpa using summable_borelPMF_mul_pow hθ0 hθ1 zero_le_one le_rfl 1
    have hsplit : (∑' k : ℕ, ((k : ℝ) ^ 2 - (k : ℝ)) * borelPMF θ k) =
        (∑' k : ℕ, (k : ℝ) ^ 2 * borelPMF θ k) - (∑' k : ℕ, (k : ℝ) * borelPMF θ k) := by
      simp_rw [sub_mul]
      exact hs2.tsum_sub hs1
    rw [hx₀sqT'', hsplit, hM1] at hfact
    have hdiv := congrArg (fun t => t / lam) hfact.symm
    rw [mul_div_cancel_left₀ _ hlam0.ne'] at hdiv
    have hsimp : (1 + θ) * lam ^ 2 / θ ^ 3 / lam + 1 / θ = 1 / θ ^ 3 := by
      dsimp only [lam]; field_simp [hθ0.ne', hlam0.ne']; ring
    linarith
  exact ⟨hM1, hM2⟩

/-! ### Part 3: Step-1 DP Basin PGF and exact moments via Poisson convolution -/

private lemma poisson_pgf_hasSum (μ z : ℝ) :
    HasSum (fun j : ℕ => Real.exp (-μ) * μ ^ j / (j.factorial : ℝ) * z ^ j)
      (Real.exp (μ * (z - 1))) := by
  have h1 : HasSum (fun j : ℕ => (μ * z) ^ j / (j.factorial : ℝ)) (Real.exp (μ * z)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (μ * z)
  have h2 := h1.mul_left (Real.exp (-μ))
  have hexp : Real.exp (-μ) * Real.exp (μ * z) = Real.exp (μ * (z - 1)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp] at h2
  refine h2.congr_fun fun j => ?_
  rw [mul_pow]; ring

private lemma poisson_moments (μ : ℝ) :
    (∑' j : ℕ, Real.exp (-μ) * μ ^ j / (j.factorial : ℝ)) = 1 ∧
    (∑' j : ℕ, (j : ℝ) * (Real.exp (-μ) * μ ^ j / (j.factorial : ℝ))) = μ ∧
    (∑' j : ℕ, (j : ℝ) ^ 2 * (Real.exp (-μ) * μ ^ j / (j.factorial : ℝ))) = μ ^ 2 + μ := by
  have h0 : HasSum (fun j : ℕ => Real.exp (-μ) * μ ^ j / (j.factorial : ℝ)) 1 := by
    simpa using poisson_pgf_hasSum μ 1
  have h1 : HasSum (fun j : ℕ => (j : ℝ) * (Real.exp (-μ) * μ ^ j / (j.factorial : ℝ))) μ := by
    have hshift : HasSum (fun j : ℕ => μ * (Real.exp (-μ) * μ ^ j / (j.factorial : ℝ))) μ := by
      simpa using h0.mul_left μ
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    refine hshift.congr_fun fun j => ?_
    have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ j
    have hpos : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hfac, pow_succ']
    field_simp [hpos]
  have h2_fact : HasSum (fun j : ℕ => ((j : ℝ) * ((j : ℝ) - 1)) * (Real.exp (-μ) * μ ^ j / (j.factorial : ℝ))) (μ ^ 2) := by
    have hshift : HasSum (fun j : ℕ => μ ^ 2 * (Real.exp (-μ) * μ ^ j / (j.factorial : ℝ))) (μ ^ 2) := by
      simpa using h0.mul_left (μ ^ 2)
    rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, zero_mul, Nat.cast_one,
      sub_self, mul_zero, add_zero, sub_zero]
    refine hshift.congr_fun fun j => ?_
    have hfac1 : ((j + 2).factorial : ℝ) = ((j + 2 : ℕ) : ℝ) * ((j + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (j + 1)
    have hfac2 : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ j
    have hp1 : ((j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hp2 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hfac1, hfac2, show μ ^ (j + 2) = μ ^ 2 * μ ^ j by rw [pow_add]; ring,
      show (((j + 2 : ℕ) : ℝ) - 1) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
    field_simp [hp1, hp2]
  have h2 : HasSum (fun j : ℕ => (j : ℝ) ^ 2 * (Real.exp (-μ) * μ ^ j / (j.factorial : ℝ))) (μ ^ 2 + μ) := by
    have hadd := h2_fact.add h1
    refine hadd.congr_fun fun j => by ring
  exact ⟨h0.tsum_eq, h1.tsum_eq, h2.tsum_eq⟩

private lemma step1_double_sum_fubini {θ : ℝ} (_hθ0 : 0 < θ) (hθ1 : θ < 1)
    (W : ℕ → ℝ) (hW_nn : ∀ n, 0 ≤ W n)
    (hinner_sum : ∀ k : ℕ, Summable (fun j : ℕ =>
      W (k + j) * (borelPMF θ (k + 1) *
        (Real.exp (-θ * ((k + 1 : ℕ) : ℝ)) * (θ * ((k + 1 : ℕ) : ℝ)) ^ j / (j.factorial : ℝ)))))
    (houter_sum : Summable (fun k : ℕ => ∑' j : ℕ,
      W (k + j) * (borelPMF θ (k + 1) *
        (Real.exp (-θ * ((k + 1 : ℕ) : ℝ)) * (θ * ((k + 1 : ℕ) : ℝ)) ^ j / (j.factorial : ℝ))))) :
    (∑' n : ℕ, W n * step1BasinPMF θ n) =
      ∑' k : ℕ, ∑' j : ℕ,
        W (k + j) * (borelPMF θ (k + 1) *
          (Real.exp (-θ * ((k + 1 : ℕ) : ℝ)) * (θ * ((k + 1 : ℕ) : ℝ)) ^ j / (j.factorial : ℝ))) := by
  let f : ℕ × ℕ → ℝ := fun p =>
    W (p.1 + p.2) * (borelPMF θ (p.1 + 1) *
      (Real.exp (-θ * ((p.1 + 1 : ℕ) : ℝ)) * (θ * ((p.1 + 1 : ℕ) : ℝ)) ^ p.2 / (p.2.factorial : ℝ)))
  have hf_nn : ∀ p : ℕ × ℕ, 0 ≤ f p := fun ⟨k, j⟩ => by
    have := borelPMF_nonneg hθ1.le (k + 1)
    have := hW_nn (k + j)
    positivity
  have hf_sum : Summable f :=
    (summable_prod_of_nonneg hf_nn).mpr ⟨hinner_sum, houter_sum⟩
  rw [← hf_sum.tsum_prod]
  let e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨n, k⟩ => (k.val, n - k.val)
      invFun := fun ⟨k, j⟩ => ⟨k + j, ⟨k, by omega⟩⟩
      left_inv := fun ⟨n, k⟩ => by
        have hkn : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
        have hadd : k.val + (n - k.val) = n := Nat.add_sub_of_le hkn
        refine Sigma.ext hadd ?_
        exact (Fin.heq_ext_iff (congrArg (· + 1) hadd)).mpr rfl
      right_inv := fun ⟨k, j⟩ => by simp }
  have hfe : Summable (fun c : Σ n : ℕ, Fin (n + 1) => f (e c)) :=
    hf_sum.comp_injective e.injective
  rw [← Equiv.tsum_eq e f, hfe.tsum_sigma]
  refine tsum_congr fun n => ?_
  rw [tsum_fintype]
  change _ = ∑ k : Fin (n + 1),
    W (k.val + (n - k.val)) * (borelPMF θ (k.val + 1) *
      (Real.exp (-θ * ((k.val + 1 : ℕ) : ℝ)) * (θ * ((k.val + 1 : ℕ) : ℝ)) ^ (n - k.val) / ((n - k.val).factorial : ℝ)))
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    W (k + (n - k)) * (borelPMF θ (k + 1) *
      (Real.exp (-θ * ((k + 1 : ℕ) : ℝ)) * (θ * ((k + 1 : ℕ) : ℝ)) ^ (n - k) / ((n - k).factorial : ℝ))))]
  unfold step1BasinPMF
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.add_sub_of_le hkn]

lemma step1BasinPGF_eq {θ z : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hz0 : 0 < z) (hz1 : z ≤ 1) :
    step1BasinPGF θ z = borelPGF θ (z * Real.exp (θ * (z - 1))) / z := by
  unfold step1BasinPGF
  have hrew : (∑' n : ℕ, step1BasinPMF θ n * z ^ n) = ∑' n : ℕ, z ^ n * step1BasinPMF θ n :=
    tsum_congr fun n => mul_comm _ _
  rw [hrew]
  have hinner : ∀ k : ℕ, HasSum (fun j : ℕ =>
      z ^ (k + j) * (borelPMF θ (k + 1) *
        (Real.exp (-θ * ((k + 1 : ℕ) : ℝ)) * (θ * ((k + 1 : ℕ) : ℝ)) ^ j / (j.factorial : ℝ))))
      (borelPMF θ (k + 1) * (z * Real.exp (θ * (z - 1))) ^ (k + 1) / z) := by
    intro k
    have hp := (poisson_pgf_hasSum (θ * ((k + 1 : ℕ) : ℝ)) z).mul_left (borelPMF θ (k + 1) * z ^ k)
    have hrhs : borelPMF θ (k + 1) * z ^ k * Real.exp (θ * ((k + 1 : ℕ) : ℝ) * (z - 1)) =
        borelPMF θ (k + 1) * (z * Real.exp (θ * (z - 1))) ^ (k + 1) / z := by
      rw [mul_pow, ← Real.exp_nat_mul, pow_succ]
      have : ((k + 1 : ℕ) : ℝ) * (θ * (z - 1)) = θ * ((k + 1 : ℕ) : ℝ) * (z - 1) := by ring
      rw [this]; field_simp [hz0.ne']
    rw [hrhs] at hp
    refine hp.congr_fun fun j => ?_
    rw [pow_add, neg_mul]; ring
  have hze_nn : 0 ≤ z * Real.exp (θ * (z - 1)) := by positivity
  have hze_le : z * Real.exp (θ * (z - 1)) ≤ 1 := by
    have he : Real.exp (θ * (z - 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  have houter : Summable (fun k : ℕ =>
      borelPMF θ (k + 1) * (z * Real.exp (θ * (z - 1))) ^ (k + 1) / z) := by
    have hs := summable_borelPMF_mul_pow hθ0 hθ1 hze_nn hze_le 0
    simp only [pow_zero, one_mul] at hs
    exact (hs.comp_injective Nat.succ_injective).div_const z
  rw [step1_double_sum_fubini hθ0 hθ1 (fun n => z ^ n) (fun _ => by positivity)
    (fun k => (hinner k).summable)
    (houter.congr fun k => (hinner k).tsum_eq.symm)]
  simp_rw [fun k => (hinner k).tsum_eq]
  rw [tsum_div_const]
  congr 1
  unfold borelPGF
  have hs := summable_borelPMF_mul_pow hθ0 hθ1 hze_nn hze_le 0
  simp only [pow_zero, one_mul] at hs
  rw [hs.tsum_eq_zero_add]
  simp [borelPMF]

lemma step1Basin_moments {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (∑' n : ℕ, step1BasinPMF θ n) = 1 ∧
    (∑' n : ℕ, (n : ℝ) * step1BasinPMF θ n) = 1 / θ ∧
    (∑' n : ℕ, (n : ℝ) ^ 2 * step1BasinPMF θ n) = (1 + 2 * θ - θ ^ 2) / θ ^ 3 := by
  have hB0 : (∑' k : ℕ, borelPMF θ (k + 1)) = 1 := by
    have hs : Summable (fun k : ℕ => borelPMF θ k) := by
      simpa using summable_borelPMF_mul_pow hθ0 hθ1 zero_le_one le_rfl 0
    have h := tsum_borelPMF_eq_one hθ0 hθ1
    rw [hs.tsum_eq_zero_add] at h
    simpa [borelPMF] using h
  have hB1 : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * borelPMF θ (k + 1)) = 1 / θ := by
    have hs : Summable (fun k : ℕ => (k : ℝ) * borelPMF θ k) := by
      simpa using summable_borelPMF_mul_pow hθ0 hθ1 zero_le_one le_rfl 1
    have h := (tsum_mul_borelPMF_eq hθ0 hθ1).1
    rw [hs.tsum_eq_zero_add] at h
    simpa [borelPMF] using h
  have hB2 : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 * borelPMF θ (k + 1)) = 1 / θ ^ 3 := by
    have hs : Summable (fun k : ℕ => (k : ℝ) ^ 2 * borelPMF θ k) := by
      simpa using summable_borelPMF_mul_pow hθ0 hθ1 zero_le_one le_rfl 2
    have h := (tsum_mul_borelPMF_eq hθ0 hθ1).2
    rw [hs.tsum_eq_zero_add] at h
    simpa [borelPMF] using h
  have hsB0 : Summable (fun k : ℕ => borelPMF θ (k + 1)) := by
    have hs : Summable (fun k : ℕ => borelPMF θ k) := by
      simpa using summable_borelPMF_mul_pow hθ0 hθ1 zero_le_one le_rfl 0
    exact hs.comp_injective Nat.succ_injective
  have hsB1 : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * borelPMF θ (k + 1)) := by
    have hs : Summable (fun k : ℕ => (k : ℝ) * borelPMF θ k) := by
      simpa using summable_borelPMF_mul_pow hθ0 hθ1 zero_le_one le_rfl 1
    exact hs.comp_injective Nat.succ_injective
  have hsB2 : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 * borelPMF θ (k + 1)) := by
    have hs : Summable (fun k : ℕ => (k : ℝ) ^ 2 * borelPMF θ k) := by
      simpa using summable_borelPMF_mul_pow hθ0 hθ1 zero_le_one le_rfl 2
    exact hs.comp_injective Nat.succ_injective
  -- Moment 0
  have hM0 : (∑' n : ℕ, step1BasinPMF θ n) = 1 := by
    have h := step1_double_sum_fubini hθ0 hθ1 (fun _ => 1) (fun _ => zero_le_one)
    have hinner : ∀ k : ℕ, HasSum (fun j : ℕ =>
        (1 : ℝ) * (borelPMF θ (k + 1) *
          (Real.exp (-θ * ((k + 1 : ℕ) : ℝ)) * (θ * ((k + 1 : ℕ) : ℝ)) ^ j / (j.factorial : ℝ))))
        (borelPMF θ (k + 1)) := by
      intro k
      have hp := (poisson_pgf_hasSum (θ * ((k + 1 : ℕ) : ℝ)) 1).mul_left (borelPMF θ (k + 1))
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one, one_pow] at hp
      exact hp.congr_fun fun j => by rw [neg_mul]; ring
    have h0 := h (fun k => (hinner k).summable) (hsB0.congr fun k => (hinner k).tsum_eq.symm)
    have h1 : (∑' n : ℕ, step1BasinPMF θ n) = ∑' n : ℕ, (1 : ℝ) * step1BasinPMF θ n :=
      tsum_congr fun _ => (one_mul _).symm
    rw [h1, h0]
    simp_rw [fun k => (hinner k).tsum_eq]
    exact hB0
  -- Moment 1
  have hM1 : (∑' n : ℕ, (n : ℝ) * step1BasinPMF θ n) = 1 / θ := by
    have hinner : ∀ k : ℕ, HasSum (fun j : ℕ =>
        ((k + j : ℕ) : ℝ) * (borelPMF θ (k + 1) *
          (Real.exp (-θ * ((k + 1 : ℕ) : ℝ)) * (θ * ((k + 1 : ℕ) : ℝ)) ^ j / (j.factorial : ℝ))))
        ((1 + θ) * (((k + 1 : ℕ) : ℝ) * borelPMF θ (k + 1)) - borelPMF θ (k + 1)) := by
      intro k
      set μ := θ * ((k + 1 : ℕ) : ℝ)
      have hp0 : HasSum (fun j : ℕ => Real.exp (-μ) * μ ^ j / (j.factorial : ℝ)) 1 := by
        simpa using poisson_pgf_hasSum μ 1
      have hp1 : HasSum (fun j : ℕ => (j : ℝ) * (Real.exp (-μ) * μ ^ j / (j.factorial : ℝ))) μ := by
        have hshift : HasSum (fun j : ℕ => μ * (Real.exp (-μ) * μ ^ j / (j.factorial : ℝ))) μ := by
          simpa using hp0.mul_left μ
        rw [← hasSum_nat_add_iff' 1]
        simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
        refine hshift.congr_fun fun j => ?_
        have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ j
        have hpos : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hfac, pow_succ']; field_simp [hpos]
      have hcomb := ((hp0.mul_left (k : ℝ)).add hp1).mul_left (borelPMF θ (k + 1))
      have hrhs : borelPMF θ (k + 1) * ((k : ℝ) * 1 + μ) =
          (1 + θ) * (((k + 1 : ℕ) : ℝ) * borelPMF θ (k + 1)) - borelPMF θ (k + 1) := by
        dsimp only [μ]; push_cast; ring
      rw [hrhs] at hcomb
      refine hcomb.congr_fun fun j => ?_
      dsimp only [μ]; push_cast; rw [neg_mul]; ring
    have houter : Summable (fun k : ℕ =>
        (1 + θ) * (((k + 1 : ℕ) : ℝ) * borelPMF θ (k + 1)) - borelPMF θ (k + 1)) :=
      (hsB1.mul_left (1 + θ)).sub hsB0
    rw [step1_double_sum_fubini hθ0 hθ1 (fun n => (n : ℝ)) (fun _ => Nat.cast_nonneg _)
      (fun k => (hinner k).summable) (houter.congr fun k => (hinner k).tsum_eq.symm)]
    simp_rw [fun k => (hinner k).tsum_eq]
    rw [(hsB1.mul_left (1 + θ)).tsum_sub hsB0, tsum_mul_left, hB1, hB0]
    field_simp [hθ0.ne']; ring
  -- Moment 2
  have hM2 : (∑' n : ℕ, (n : ℝ) ^ 2 * step1BasinPMF θ n) = (1 + 2 * θ - θ ^ 2) / θ ^ 3 := by
    have hinner : ∀ k : ℕ, HasSum (fun j : ℕ =>
        ((k + j : ℕ) : ℝ) ^ 2 * (borelPMF θ (k + 1) *
          (Real.exp (-θ * ((k + 1 : ℕ) : ℝ)) * (θ * ((k + 1 : ℕ) : ℝ)) ^ j / (j.factorial : ℝ))))
        ((1 + θ) ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 * borelPMF θ (k + 1)) -
          (2 + θ) * (((k + 1 : ℕ) : ℝ) * borelPMF θ (k + 1)) + borelPMF θ (k + 1)) := by
      intro k
      set μ := θ * ((k + 1 : ℕ) : ℝ)
      have hp0 : HasSum (fun j : ℕ => Real.exp (-μ) * μ ^ j / (j.factorial : ℝ)) 1 := by
        simpa using poisson_pgf_hasSum μ 1
      have hp1 : HasSum (fun j : ℕ => (j : ℝ) * (Real.exp (-μ) * μ ^ j / (j.factorial : ℝ))) μ := by
        have hshift : HasSum (fun j : ℕ => μ * (Real.exp (-μ) * μ ^ j / (j.factorial : ℝ))) μ := by
          simpa using hp0.mul_left μ
        rw [← hasSum_nat_add_iff' 1]
        simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
        refine hshift.congr_fun fun j => ?_
        have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ j
        have hpos : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hfac, pow_succ']; field_simp [hpos]
      have hp2 : HasSum (fun j : ℕ => (j : ℝ) ^ 2 * (Real.exp (-μ) * μ ^ j / (j.factorial : ℝ))) (μ ^ 2 + μ) := by
        have hfact : HasSum (fun j : ℕ => ((j : ℝ) * ((j : ℝ) - 1)) * (Real.exp (-μ) * μ ^ j / (j.factorial : ℝ))) (μ ^ 2) := by
          have hshift : HasSum (fun j : ℕ => μ ^ 2 * (Real.exp (-μ) * μ ^ j / (j.factorial : ℝ))) (μ ^ 2) := by
            simpa using hp0.mul_left (μ ^ 2)
          rw [← hasSum_nat_add_iff' 2]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, zero_mul, Nat.cast_one,
            sub_self, mul_zero, add_zero, sub_zero]
          refine hshift.congr_fun fun j => ?_
          have hfac1 : ((j + 2).factorial : ℝ) = ((j + 2 : ℕ) : ℝ) * ((j + 1).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_succ (j + 1)
          have hfac2 : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_succ j
          have hp1' : ((j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          have hp2' : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [hfac1, hfac2, show μ ^ (j + 2) = μ ^ 2 * μ ^ j by rw [pow_add]; ring,
            show (((j + 2 : ℕ) : ℝ) - 1) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
          field_simp [hp1', hp2']
        exact (hfact.add hp1).congr_fun fun j => by ring
      have hcomb := (((hp0.mul_left ((k : ℝ) ^ 2)).add (hp1.mul_left (2 * (k : ℝ)))).add hp2).mul_left
        (borelPMF θ (k + 1))
      have hrhs : borelPMF θ (k + 1) * ((k : ℝ) ^ 2 * 1 + 2 * (k : ℝ) * μ + (μ ^ 2 + μ)) =
          (1 + θ) ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 * borelPMF θ (k + 1)) -
            (2 + θ) * (((k + 1 : ℕ) : ℝ) * borelPMF θ (k + 1)) + borelPMF θ (k + 1) := by
        dsimp only [μ]; push_cast; ring
      rw [hrhs] at hcomb
      refine hcomb.congr_fun fun j => ?_
      dsimp only [μ]; push_cast; rw [neg_mul]; ring
    have houter : Summable (fun k : ℕ =>
        (1 + θ) ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 * borelPMF θ (k + 1)) -
          (2 + θ) * (((k + 1 : ℕ) : ℝ) * borelPMF θ (k + 1)) + borelPMF θ (k + 1)) :=
      ((hsB2.mul_left ((1 + θ) ^ 2)).sub (hsB1.mul_left (2 + θ))).add hsB0
    rw [step1_double_sum_fubini hθ0 hθ1 (fun n => (n : ℝ) ^ 2) (fun _ => by positivity)
      (fun k => (hinner k).summable) (houter.congr fun k => (hinner k).tsum_eq.symm)]
    simp_rw [fun k => (hinner k).tsum_eq]
    rw [((hsB2.mul_left ((1 + θ) ^ 2)).sub (hsB1.mul_left (2 + θ))).tsum_add hsB0,
      (hsB2.mul_left ((1 + θ) ^ 2)).tsum_sub (hsB1.mul_left (2 + θ)),
      tsum_mul_left, tsum_mul_left, hB2, hB1, hB0]
    field_simp [hθ0.ne']; ring
  exact ⟨hM0, hM1, hM2⟩

/-! ### Part 4: Universal Borel scaling sandwich -/

private lemma neg_log_one_sub_ge {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    u + u ^ 2 / 2 ≤ -Real.log (1 - u) := by
  let g : ℝ → ℝ := fun x => -Real.log (1 - x) - x - x ^ 2 / 2
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv_g : ∀ x ∈ Set.Ioo (0 : ℝ) u, HasDerivAt g (x ^ 2 / (1 - x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => -Real.log (1 - t)) (-(-1 / (1 - x))) x :=
      (h1.log (by linarith [hx.2])).neg
    have h3 : HasDerivAt g (-(-1 / (1 - x)) - 1 - 2 * x ^ 1 / 2) x :=
      (h2.sub (hasDerivAt_id' x)).sub ((hasDerivAt_pow 2 x).div_const 2)
    refine h3.congr_deriv ?_
    have hne : 1 - x ≠ 0 := by linarith [hx.2]
    field_simp [hne]; ring
  have hmono : MonotoneOn g (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
    · refine ((Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn
        (fun x hx => by simp only [Pi.sub_apply, id_eq, Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hx.2])).neg.sub continuousOn_id).sub
        ((continuous_pow 2).div_const 2).continuousOn
    · intro x hx; rw [interior_Icc] at hx
      exact (hderiv_g x hx).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(hderiv_g x hx).deriv]
      have : 0 < 1 - x := by linarith [hx.2]
      positivity
  have hge := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  dsimp only [g] at hge hg0
  linarith

private lemma exp_neg_le_one_sub_add_sq {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv_g : ∀ x : ℝ, HasDerivAt g (x - 1 + Real.exp (-x)) x := by
    intro x
    have h1 : HasDerivAt g (0 - 1 + 2 * x ^ 1 / 2 - Real.exp (-x) * (-1)) x :=
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).add
        ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_id' x).neg.exp)
    exact h1.congr_deriv (by ring)
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · exact (((continuous_const.sub continuous_id).add ((continuous_pow 2).div_const 2)).sub
        (Real.continuous_exp.comp continuous_neg)).continuousOn
    · intro x _
      exact (hderiv_g x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hderiv_g x).deriv]
      linarith [Real.add_one_le_exp (-x)]
  have hge := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp only [g] at hge hg0
  linarith

lemma borelPGF_pos_and_le_one {θ z : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hz0 : 0 < z) (hz1 : z ≤ 1) :
    0 < borelPGF θ z ∧ borelPGF θ z ≤ 1 := by
  have hs := summable_borelPMF_mul_pow hθ0 hθ1 hz0.le hz1 0
  simp only [pow_zero, one_mul] at hs
  have hpos : 0 < borelPGF θ z := by
    unfold borelPGF
    have hterm1 : 0 < borelPMF θ 1 * z ^ 1 := by
      unfold borelPMF; simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero, pow_one,
        Nat.factorial_one, Nat.cast_one, div_one, mul_one]
      positivity
    exact lt_of_lt_of_le hterm1 (hs.le_tsum 1 fun k _ => by have := borelPMF_nonneg hθ1.le k; positivity)
  have hle1 : borelPGF θ z ≤ 1 := by
    rw [← tsum_borelPMF_eq_one hθ0 hθ1]
    have hs1 : Summable (fun k : ℕ => borelPMF θ k) := by
      simpa using summable_borelPMF_mul_pow hθ0 hθ1 zero_le_one le_rfl 0
    exact hs.tsum_le_tsum (fun k => by
      have := borelPMF_nonneg hθ1.le k
      calc borelPMF θ k * z ^ k ≤ borelPMF θ k * 1 := by gcongr; exact pow_le_one₀ hz0.le hz1
        _ = borelPMF θ k := mul_one _) hs1
  exact ⟨hpos, hle1⟩

lemma borel_scaling_sandwich {θ s : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hs : 0 ≤ s) :
    θ * (Real.sqrt (1 + 2 * s) - 1) - s * θ ^ 2 ≤ 1 - borelPGF θ (Real.exp (-s * θ ^ 2)) ∧
    1 - borelPGF θ (Real.exp (-s * θ ^ 2)) ≤ θ * (Real.sqrt (1 + 2 * s) - 1) := by
  let z := Real.exp (-s * θ ^ 2)
  have hz0 : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  obtain ⟨hw0, hw1⟩ := borelPGF_pos_and_le_one hθ0 hθ1 hz0 hz1
  let w := borelPGF θ z
  let u := 1 - w
  have hu0 : 0 ≤ u := by dsimp only [u, w]; linarith
  have hu1 : u < 1 := by dsimp only [u, w]; linarith
  have hfe := borelPGF_functional_eq hθ0 hθ1 hz0.le hz1
  let t := s * θ ^ 2 + (1 - θ) * u
  have ht0 : 0 ≤ t := by
    have h1 : 0 ≤ 1 - θ := by linarith
    dsimp only [t]; positivity
  have h1mu : 1 - u = Real.exp (-t) := by
    have hw_eq : 1 - u = w := by dsimp only [u]; ring
    rw [hw_eq]
    change borelPGF θ z = Real.exp (-t)
    rw [hfe]
    dsimp only [z, t, u, w]
    rw [← Real.exp_add]; congr 1; ring
  have hneglog : -Real.log (1 - u) = t := by
    rw [h1mu, Real.log_exp, neg_neg]
  have hsq_pos : 0 ≤ 1 + 2 * s := by linarith
  constructor
  · -- Lower bound: `θ * (√(1 + 2 s) - 1) - s * θ^2 ≤ u`
    have hexp_le := exp_neg_le_one_sub_add_sq ht0
    rw [← h1mu] at hexp_le
    let v := u + s * θ ^ 2
    have htv : t ≤ v := by dsimp only [t, v]; nlinarith
    have hsq_ineq : θ ^ 2 * (1 + 2 * s) ≤ (v + θ) ^ 2 := by
      have ht_sq : t ^ 2 ≤ v ^ 2 := by nlinarith
      have htu : t - u = s * θ ^ 2 - θ * u := by dsimp only [t]; ring
      have h1 : s * θ ^ 2 - θ * v ≤ t - u := by
        rw [htu]; dsimp only [v]
        have hpos3 : 0 ≤ θ * (s * θ ^ 2) := by positivity
        linarith
      have h2 : s * θ ^ 2 - θ * v ≤ v ^ 2 / 2 := by linarith
      nlinarith
    have hvθ_pos : 0 ≤ v + θ := by dsimp only [v]; positivity
    have hsqrt_le : θ * Real.sqrt (1 + 2 * s) ≤ v + θ := by
      have hlhs : θ * Real.sqrt (1 + 2 * s) = Real.sqrt (θ ^ 2 * (1 + 2 * s)) := by
        rw [Real.sqrt_mul (sq_nonneg θ), Real.sqrt_sq hθ0.le]
      rw [hlhs, ← Real.sqrt_sq hvθ_pos]
      exact Real.sqrt_le_sqrt hsq_ineq
    dsimp only [v] at hsqrt_le
    linarith
  · -- Upper bound: `u ≤ θ * (√(1 + 2 s) - 1)`
    have hlog_ge := neg_log_one_sub_ge hu0 hu1
    rw [hneglog] at hlog_ge
    have hsq_ineq : (u + θ) ^ 2 ≤ θ ^ 2 * (1 + 2 * s) := by
      dsimp only [t] at hlog_ge; nlinarith
    have huθ_nn : 0 ≤ u + θ := by linarith
    have hsqrt_ge : u + θ ≤ θ * Real.sqrt (1 + 2 * s) := by
      have hrhs : θ * Real.sqrt (1 + 2 * s) = Real.sqrt (θ ^ 2 * (1 + 2 * s)) := by
        rw [Real.sqrt_mul (sq_nonneg θ), Real.sqrt_sq hθ0.le]
      rw [hrhs, ← Real.sqrt_sq huθ_nn]
      exact Real.sqrt_le_sqrt hsq_ineq
    linarith

/-! ### Part 5: Inverse-Gaussian `IG(1, c₁²)` slot-traffic limits -/

private lemma tendsto_one_sub_pow_of_mul {u : ℕ → ℝ} {M : ℕ → ℕ} {L : ℝ}
    (hu : Tendsto u atTop (𝓝 0))
    (hMu : Tendsto (fun n => (M n : ℝ) * u n) atTop (𝓝 L)) :
    Tendsto (fun n => (1 - u n) ^ (M n)) atTop (𝓝 (Real.exp (-L))) := by
  have hpos_ev : ∀ᶠ n in atTop, 0 < 1 - u n := by
    have h1 := hu.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [h1] with n hn
    have hn' : |u n| < 1 / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hn
    linarith [(abs_lt.mp hn').2]
  have hlog_ratio : Tendsto (fun n => (M n : ℝ) * Real.log (1 - u n)) atTop (𝓝 (-L)) := by
    -- Use `-u - 2 * u^2 ≤ log (1 - u) ≤ -u` for `|u| < 1/2`.
    have hbounds : ∀ᶠ n in atTop,
        -((M n : ℝ) * u n) - 2 * ((M n : ℝ) * u n) * u n ≤ (M n : ℝ) * Real.log (1 - u n) ∧
        (M n : ℝ) * Real.log (1 - u n) ≤ -((M n : ℝ) * u n) := by
      have h1 := hu.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [h1] with n hn
      have hu_abs : |u n| < 1 / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hn
      have hu_lt : u n < 1 / 2 := (abs_lt.mp hu_abs).2
      have h1mu : 0 < 1 - u n := by linarith
      have hupper : Real.log (1 - u n) ≤ -u n := by
        linarith [Real.log_le_sub_one_of_pos h1mu]
      have hlower : -u n - 2 * u n ^ 2 ≤ Real.log (1 - u n) := by
        have hinv : Real.log (1 - u n) ≥ -u n / (1 - u n) := by
          have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mu)
          rw [Real.log_inv] at h2
          have h3 : (1 - u n)⁻¹ - 1 = u n / (1 - u n) := by field_simp [h1mu.ne']; ring
          have h4 : -(u n / (1 - u n)) = -u n / (1 - u n) := by ring
          linarith
        have hdiff : -u n - 2 * u n ^ 2 ≤ -u n / (1 - u n) := by
          rw [le_div_iff₀ h1mu]
          have h0 : 0 ≤ u n ^ 2 * (1 - 2 * u n) := mul_nonneg (sq_nonneg _) (by linarith)
          linarith [show (-u n - 2 * u n ^ 2) * (1 - u n) = -u n - u n ^ 2 * (1 - 2 * u n) by ring]
        linarith
      constructor
      · have hmul := mul_le_mul_of_nonneg_left hlower (Nat.cast_nonneg (M n))
        linarith [show (M n : ℝ) * (-u n - 2 * u n ^ 2) = -((M n : ℝ) * u n) - 2 * ((M n : ℝ) * u n) * u n by ring]
      · have := mul_le_mul_of_nonneg_left hupper (Nat.cast_nonneg (M n))
        linarith
    have hlo_lim : Tendsto (fun n => -((M n : ℝ) * u n) - 2 * ((M n : ℝ) * u n) * u n) atTop (𝓝 (-L)) := by
      have h1 := hMu.neg.sub ((hMu.const_mul 2).mul hu)
      simpa only [mul_zero, sub_zero] using h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hMu.neg
      (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)
  have hexp_lim : Tendsto (fun n => Real.exp ((M n : ℝ) * Real.log (1 - u n))) atTop (𝓝 (Real.exp (-L))) :=
    (Real.continuous_exp.tendsto (-L)).comp hlog_ratio
  refine hexp_lim.congr' ?_
  filter_upwards [hpos_ev] with n hn
  rw [Real.exp_nat_mul, Real.exp_log hn]

lemma ig_slot_traffic_limits {c₁ : ℝ} (hc₁ : 0 < c₁)
    (θ : ℕ → ℝ) (M : ℕ → ℕ)
    (hθ_ev : ∀ᶠ n in atTop, 0 < θ n ∧ θ n < 1)
    (hθ_lim : Tendsto θ atTop (𝓝 0))
    (hMθ_lim : Tendsto (fun n => (M n : ℝ) * θ n) atTop (𝓝 (c₁ ^ 2)))
    (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun n => (borelPGF (θ n) (Real.exp (-s * θ n / (M n : ℝ)))) ^ (M n))
      atTop (𝓝 (Real.exp (-c₁ ^ 2 * (Real.sqrt (1 + 2 * s / c₁ ^ 2) - 1)))) ∧
    Tendsto (fun n => (step1BasinPGF (θ n) (Real.exp (-s * θ n / (M n : ℝ)))) ^ (M n))
      atTop (𝓝 (Real.exp (-c₁ ^ 2 * (Real.sqrt (1 + 2 * s / c₁ ^ 2) - 1)))) := by
  have hc₁sq_pos : 0 < c₁ ^ 2 := by positivity
  have hMθ_pos : ∀ᶠ n in atTop, 0 < (M n : ℝ) * θ n :=
    hMθ_lim.eventually (Ioi_mem_nhds hc₁sq_pos)
  have hM_pos : ∀ᶠ n in atTop, (0 : ℝ) < (M n : ℝ) := by
    filter_upwards [hθ_ev, hMθ_pos] with n hθ hMθ
    exact pos_of_mul_pos_left hMθ hθ.1.le
  -- General helper: given any `s_seq : ℕ → ℝ` tending to `s / c₁^2` (eventually `≥ 0`),
  -- `(borelPGF (θ n) (exp (-s_seq n * (θ n)^2)))^(M n) → exp (-c₁^2 * (√(1 + 2 s / c₁^2) - 1))`.
  have hgeneral : ∀ (sseq : ℕ → ℝ), (∀ᶠ n in atTop, 0 ≤ sseq n) →
      Tendsto sseq atTop (𝓝 (s / c₁ ^ 2)) →
      Tendsto (fun n => (borelPGF (θ n) (Real.exp (-sseq n * (θ n) ^ 2))) ^ (M n))
        atTop (𝓝 (Real.exp (-c₁ ^ 2 * (Real.sqrt (1 + 2 * s / c₁ ^ 2) - 1)))) := by
    intro sseq hs_nn hs_lim
    let u : ℕ → ℝ := fun n => 1 - borelPGF (θ n) (Real.exp (-sseq n * (θ n) ^ 2))
    have hphi_lim : Tendsto (fun n => Real.sqrt (1 + 2 * sseq n) - 1) atTop
        (𝓝 (Real.sqrt (1 + 2 * (s / c₁ ^ 2)) - 1)) :=
      ((tendsto_const_nhds.add (tendsto_const_nhds.mul hs_lim)).sqrt).sub tendsto_const_nhds
    have hsand : ∀ᶠ n in atTop,
        θ n * (Real.sqrt (1 + 2 * sseq n) - 1) - sseq n * (θ n) ^ 2 ≤ u n ∧
        u n ≤ θ n * (Real.sqrt (1 + 2 * sseq n) - 1) := by
      filter_upwards [hθ_ev, hs_nn] with n hθ hsn
      exact borel_scaling_sandwich hθ.1 hθ.2 hsn
    have hu_lim : Tendsto u atTop (𝓝 0) := by
      have hlo : Tendsto (fun n => θ n * (Real.sqrt (1 + 2 * sseq n) - 1) - sseq n * (θ n) ^ 2) atTop (𝓝 0) := by
        simpa using (hθ_lim.mul hphi_lim).sub (hs_lim.mul (hθ_lim.pow 2))
      have hhi : Tendsto (fun n => θ n * (Real.sqrt (1 + 2 * sseq n) - 1)) atTop (𝓝 0) := by
        simpa using hθ_lim.mul hphi_lim
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
        (hsand.mono fun _ h => h.1) (hsand.mono fun _ h => h.2)
    have hMu_lim : Tendsto (fun n => (M n : ℝ) * u n) atTop
        (𝓝 (c₁ ^ 2 * (Real.sqrt (1 + 2 * s / c₁ ^ 2) - 1))) := by
      have hlo : Tendsto (fun n => ((M n : ℝ) * θ n) * (Real.sqrt (1 + 2 * sseq n) - 1) -
          sseq n * ((M n : ℝ) * θ n) * θ n) atTop
          (𝓝 (c₁ ^ 2 * (Real.sqrt (1 + 2 * s / c₁ ^ 2) - 1))) := by
        have h1 := (hMθ_lim.mul hphi_lim).sub ((hs_lim.mul hMθ_lim).mul hθ_lim)
        simpa [mul_div_assoc] using h1
      have hhi : Tendsto (fun n => ((M n : ℝ) * θ n) * (Real.sqrt (1 + 2 * sseq n) - 1)) atTop
          (𝓝 (c₁ ^ 2 * (Real.sqrt (1 + 2 * s / c₁ ^ 2) - 1))) := by
        simpa [mul_div_assoc] using hMθ_lim.mul hphi_lim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [hsand] with n hn
        have := mul_le_mul_of_nonneg_left hn.1 (Nat.cast_nonneg (M n))
        linarith
      · filter_upwards [hsand] with n hn
        have := mul_le_mul_of_nonneg_left hn.2 (Nat.cast_nonneg (M n))
        linarith
    have hpow := tendsto_one_sub_pow_of_mul hu_lim hMu_lim
    rw [show -(c₁ ^ 2 * (Real.sqrt (1 + 2 * s / c₁ ^ 2) - 1)) =
        -c₁ ^ 2 * (Real.sqrt (1 + 2 * s / c₁ ^ 2) - 1) by ring] at hpow
    refine hpow.congr' ?_
    filter_upwards with n
    simp only [u, sub_sub_cancel]
  -- Part A: Borel PGF limit
  have hB_lim :
      Tendsto (fun n => (borelPGF (θ n) (Real.exp (-s * θ n / (M n : ℝ)))) ^ (M n))
        atTop (𝓝 (Real.exp (-c₁ ^ 2 * (Real.sqrt (1 + 2 * s / c₁ ^ 2) - 1)))) := by
    let sseq : ℕ → ℝ := fun n => s / ((M n : ℝ) * θ n)
    have hs_nn : ∀ᶠ n in atTop, 0 ≤ sseq n := by
      filter_upwards [hMθ_pos] with n hMθ; dsimp only [sseq]; positivity
    have hs_lim : Tendsto sseq atTop (𝓝 (s / c₁ ^ 2)) :=
      tendsto_const_nhds.div hMθ_lim hc₁sq_pos.ne'
    refine (hgeneral sseq hs_nn hs_lim).congr' ?_
    filter_upwards [hθ_ev, hM_pos] with n hθ hM
    congr 2; dsimp only [sseq]; field_simp [hθ.1.ne', hM.ne']
  -- Part B: Step-1 Basin PGF limit
  have hS_lim :
      Tendsto (fun n => (step1BasinPGF (θ n) (Real.exp (-s * θ n / (M n : ℝ)))) ^ (M n))
        atTop (𝓝 (Real.exp (-c₁ ^ 2 * (Real.sqrt (1 + 2 * s / c₁ ^ 2) - 1)))) := by
    let sseq : ℕ → ℝ := fun n =>
      s / ((M n : ℝ) * θ n) + (1 - Real.exp (-s * θ n / (M n : ℝ))) / θ n
    have hs_nn : ∀ᶠ n in atTop, 0 ≤ sseq n := by
      filter_upwards [hθ_ev, hMθ_pos, hM_pos] with n hθ hMθ hM
      dsimp only [sseq]
      have he1 : Real.exp (-s * θ n / (M n : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          rw [div_nonpos_iff]; right; exact ⟨by nlinarith [hθ.1], hM.le⟩)
      have h1 : 0 ≤ (1 - Real.exp (-s * θ n / (M n : ℝ))) / θ n := div_nonneg (by linarith) hθ.1.le
      have h2 : 0 ≤ s / ((M n : ℝ) * θ n) := by positivity
      linarith
    have hM_inv_lim : Tendsto (fun n => 1 / (M n : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => θ n / ((M n : ℝ) * θ n)) atTop (𝓝 (0 / c₁ ^ 2)) :=
        hθ_lim.div hMθ_lim hc₁sq_pos.ne'
      rw [zero_div] at h1
      refine h1.congr' ?_
      filter_upwards [hθ_ev] with n hθ
      field_simp [hθ.1.ne']
    have hextra_lim : Tendsto (fun n => (1 - Real.exp (-s * θ n / (M n : ℝ))) / θ n) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa [one_div] using hM_inv_lim.const_mul s) ?_ ?_
      · filter_upwards [hθ_ev, hM_pos] with n hθ hM
        have he1 : Real.exp (-s * θ n / (M n : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            rw [div_nonpos_iff]; right; exact ⟨by nlinarith [hθ.1], hM.le⟩)
        exact div_nonneg (by linarith) hθ.1.le
      · filter_upwards [hθ_ev, hM_pos] with n hθ hM
        have he2 : 1 - Real.exp (-s * θ n / (M n : ℝ)) ≤ s * θ n / (M n : ℝ) := by
          have := Real.add_one_le_exp (-s * θ n / (M n : ℝ))
          linarith [show -(-s * θ n / (M n : ℝ)) = s * θ n / (M n : ℝ) by ring]
        calc (1 - Real.exp (-s * θ n / (M n : ℝ))) / θ n
            ≤ (s * θ n / (M n : ℝ)) / θ n := div_le_div_of_nonneg_right he2 hθ.1.le
          _ = s * (M n : ℝ)⁻¹ := by field_simp [hθ.1.ne', hM.ne']
    have hs_lim : Tendsto sseq atTop (𝓝 (s / c₁ ^ 2)) := by
      have h1 : Tendsto (fun n => s / ((M n : ℝ) * θ n) + (1 - Real.exp (-s * θ n / (M n : ℝ))) / θ n)
          atTop (𝓝 (s / c₁ ^ 2 + 0)) :=
        ((tendsto_const_nhds (x := s)).div hMθ_lim hc₁sq_pos.ne').add hextra_lim
      rw [add_zero] at h1
      exact h1
    have hnum_lim := hgeneral sseq hs_nn hs_lim
    have hden_lim : Tendsto (fun n => (Real.exp (-s * θ n / (M n : ℝ))) ^ (M n)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n => Real.exp (-s * θ n)) atTop (𝓝 1) := by
        have h2 : Tendsto (fun n => Real.exp (-s * θ n)) atTop (𝓝 (Real.exp (-s * 0))) :=
          (Real.continuous_exp.tendsto (-s * 0)).comp (hθ_lim.const_mul (-s))
        rw [mul_zero, Real.exp_zero] at h2
        exact h2
      refine h1.congr' ?_
      filter_upwards [hM_pos] with n hM
      rw [← Real.exp_nat_mul]; congr 1; field_simp [hM.ne']
    have hquot := hnum_lim.div hden_lim one_ne_zero
    rw [div_one] at hquot
    refine hquot.congr' ?_
    filter_upwards [hθ_ev, hM_pos] with n hθ hM
    let z := Real.exp (-s * θ n / (M n : ℝ))
    have hz0 : 0 < z := Real.exp_pos _
    have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by
      rw [div_nonpos_iff]; right; exact ⟨by nlinarith [hθ.1], hM.le⟩)
    show (borelPGF (θ n) (Real.exp (-sseq n * (θ n) ^ 2))) ^ M n / z ^ M n = (step1BasinPGF (θ n) z) ^ M n
    rw [step1BasinPGF_eq hθ.1 hθ.2 hz0 hz1, div_pow]
    congr 2
    dsimp only [z, sseq]
    rw [← Real.exp_add]
    congr 1
    field_simp [hθ.1.ne', hM.ne']; ring
  exact ⟨hB_lim, hS_lim⟩

/-! ### Part 6: Inverse-Gaussian `IG(1, c₁²)` Laplace transform, mean, variance, and integrability -/

private lemma integral_gaussian_sq_half :
    ∫ y : ℝ, y ^ 2 * Real.exp (-y ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
  -- Evaluate `∫_0^∞ y^2 * exp(-y^2 / 2) dy = √(π / 2)` via FTC on `-y * exp(-y^2 / 2)` plus `integral_gaussian_Ioi`.
  have hgauss : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * y ^ 2) = Real.sqrt (Real.pi / 2) := by
    rw [integral_gaussian_Ioi (1 / 2 : ℝ)]
    have h1 : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
    rw [h1]
    have h2 : Real.sqrt (2 * Real.pi) / 2 = Real.sqrt (Real.pi / 2) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
      rw [div_eq_div_iff (by norm_num) hsq2]
      calc Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt 2
          = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt Real.pi := by ring
        _ = 2 * Real.sqrt Real.pi := by rw [Real.mul_self_sqrt (by norm_num)]
        _ = Real.sqrt Real.pi * 2 := by ring
    exact h2
  have hIoi_int : IntegrableOn (fun y : ℝ => y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) (Set.Ioi 0) volume := by
    have hdom : IntegrableOn (fun y : ℝ => (4 : ℝ) * Real.exp (-(1 / 4 : ℝ) * y ^ 2)) (Set.Ioi 0) volume :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).integrableOn.const_mul 4
    refine hdom.mono' ?_ ?_
    · exact ((continuous_pow 2).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun y _ => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : (1 / 4 : ℝ) * y ^ 2 ≤ Real.exp ((1 / 4 : ℝ) * y ^ 2) := by
        linarith [Real.add_one_le_exp ((1 / 4 : ℝ) * y ^ 2)]
      have h2 : y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2) =
          (y ^ 2 * Real.exp (-(1 / 4 : ℝ) * y ^ 2)) * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [h2]
      have h3 : y ^ 2 * Real.exp (-(1 / 4 : ℝ) * y ^ 2) ≤ 4 := by
        rw [show -(1 / 4 : ℝ) * y ^ 2 = -((1 / 4 : ℝ) * y ^ 2) by ring, Real.exp_neg,
          ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        linarith
      exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  have hIoi_eq : ∫ y in Set.Ioi (0 : ℝ), y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2) = Real.sqrt (Real.pi / 2) := by
    let F : ℝ → ℝ := fun y => -y * Real.exp (-(1 / 2 : ℝ) * y ^ 2)
    have hderiv : ∀ y ∈ Set.Ioi (0 : ℝ),
        HasDerivAt F (y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2) - Real.exp (-(1 / 2 : ℝ) * y ^ 2)) y := by
      intro y _
      have hd1 : HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * t ^ 2) (-y) y :=
        ((hasDerivAt_pow 2 y).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
      have hd := (hasDerivAt_id' y).neg.mul hd1.exp
      exact hd.congr_deriv (by simp; ring)
    have hF_lim : Tendsto F atTop (𝓝 0) := by
      have hdom : Tendsto (fun y : ℝ => 2 / y) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hdom.neg) tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        dsimp only [F]
        have h1 : (1 / 2 : ℝ) * y ^ 2 ≤ Real.exp ((1 / 2 : ℝ) * y ^ 2) := by
          linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * y ^ 2)]
        have h2 : y * Real.exp (-(1 / 2 : ℝ) * y ^ 2) ≤ 2 / y := by
          rw [show -(1 / 2 : ℝ) * y ^ 2 = -((1 / 2 : ℝ) * y ^ 2) by ring, Real.exp_neg,
            ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hy]
          nlinarith
        linarith
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        dsimp only [F]; nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * y ^ 2)]
    have hF_int : IntegrableOn (fun y : ℝ => y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2) -
        Real.exp (-(1 / 2 : ℝ) * y ^ 2)) (Set.Ioi 0) volume :=
      hIoi_int.sub (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
    have hF_cont : ContinuousWithinAt F (Set.Ici 0) 0 :=
      (continuous_id.neg.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).continuousWithinAt
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hderiv hF_int hF_lim
    rw [show F 0 = 0 by simp [F], sub_zero] at hftc
    rw [integral_sub hIoi_int (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn] at hftc
    linarith [hgauss]
  -- Even function: `∫_ℝ = 2 * ∫_{Ioi 0}`.
  have heven : ∫ y : ℝ, y ^ 2 * Real.exp (-y ^ 2 / 2) =
      2 * ∫ y in Set.Ioi (0 : ℝ), y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by
    have hrew : (fun y : ℝ => y ^ 2 * Real.exp (-y ^ 2 / 2)) =
        (fun y : ℝ => y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) := by
      funext y; congr 2; ring
    rw [hrew]
    have hfull_int : Integrable (fun y : ℝ => y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) volume := by
      have hdom : Integrable (fun y : ℝ => (4 : ℝ) * Real.exp (-(1 / 4 : ℝ) * y ^ 2)) volume :=
        (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 4
      refine hdom.mono' ?_ ?_
      · exact ((continuous_pow 2).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun y => ?_
        rw [Real.norm_of_nonneg (by positivity)]
        have h1 : (1 / 4 : ℝ) * y ^ 2 ≤ Real.exp ((1 / 4 : ℝ) * y ^ 2) := by
          linarith [Real.add_one_le_exp ((1 / 4 : ℝ) * y ^ 2)]
        have h2 : y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2) =
            (y ^ 2 * Real.exp (-(1 / 4 : ℝ) * y ^ 2)) * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [h2]
        have h3 : y ^ 2 * Real.exp (-(1 / 4 : ℝ) * y ^ 2) ≤ 4 := by
          rw [show -(1 / 4 : ℝ) * y ^ 2 = -((1 / 4 : ℝ) * y ^ 2) by ring, Real.exp_neg,
            ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
          linarith
        exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    have hsplit_int : ∫ y : ℝ, y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2) =
        (∫ y in Set.Iic (0 : ℝ), y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) +
        (∫ y in Set.Ioi (0 : ℝ), y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hfull_int.integrableOn hfull_int.integrableOn, Set.Iic_union_Ioi, Measure.restrict_univ]
    rw [hsplit_int]
    have hneg : ∫ y in Set.Iic (0 : ℝ), y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2) =
        ∫ y in Set.Ioi (0 : ℝ), y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by
      have h1 := integral_comp_neg_Ioi (0 : ℝ) (fun y : ℝ => y ^ 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2))
      simp only [neg_zero, neg_sq] at h1
      exact h1.symm
    linarith
  rw [heven, hIoi_eq]
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  calc 2 * (Real.sqrt Real.pi / Real.sqrt 2)
      = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt Real.pi / Real.sqrt 2) := by
        rw [Real.mul_self_sqrt (by norm_num)]
    _ = Real.sqrt 2 * Real.sqrt Real.pi := by field_simp [hsq2]

/-- General change-of-variables identity `y = a * t - b / t` on `Ioi 0`:
for any `a, b > 0` and any `g : ℝ → ℝ`,
`∫ t in Ioi 0, (a + b / t^2) * g (a * t - b / t) = ∫ y, g y`. -/
private lemma integral_sub_inv_subst {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (g : ℝ → ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), (a + b / t ^ 2) * g (a * t - b / t) = ∫ y : ℝ, g y := by
  let φ : ℝ → ℝ := fun t => a * t - b / t
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (a + b / t ^ 2) (Set.Ioi 0) t := by
    intro t ht
    have ht0 : t ≠ 0 := (mem_Ioi.mp ht).ne'
    have h1 : HasDerivAt (fun x : ℝ => a * x) a t :=
      ((hasDerivAt_id' t).const_mul a).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => b / x) (-b / t ^ 2) t := by
      have hinv := (hasDerivAt_inv ht0).const_mul b
      have hfun : (fun x : ℝ => b / x) = fun x : ℝ => b * x⁻¹ := by funext x; rw [div_eq_mul_inv]
      rw [hfun]
      exact hinv.congr_deriv (by field_simp [ht0])
    exact ((h1.sub h2).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : Set.InjOn φ (Set.Ioi 0) := by
    have hsm : StrictMonoOn φ (Set.Ioi 0) := by
      intro x hx y hy hxy
      dsimp only [φ]
      have hx0 : 0 < x := mem_Ioi.mp hx
      have hy0 : 0 < y := mem_Ioi.mp hy
      have h1 : a * x < a * y := mul_lt_mul_of_pos_left hxy ha
      have h2 : b / y < b / x := div_lt_div_of_pos_left hb hx0 hxy
      linarith
    exact hsm.injOn
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.univ := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_univ, iff_true]
    set d := Real.sqrt (y ^ 2 + 4 * a * b)
    have hdsq : d ^ 2 = y ^ 2 + 4 * a * b := Real.sq_sqrt (by positivity)
    have hd_gt : |y| < d := by
      have h1 : y ^ 2 < d ^ 2 := by nlinarith
      have h2 := Real.sqrt_lt_sqrt (sq_nonneg y) h1
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (Real.sqrt_nonneg _)] at h2
    have hnum_pos : 0 < y + d := by linarith [(abs_lt.mp hd_gt).1, neg_abs_le y]
    refine ⟨(y + d) / (2 * a), by positivity, ?_⟩
    dsimp only [φ]
    have h1 : (y + d) * (d - y) = 4 * a * b := by nlinarith [hdsq]
    have ha_ne : a ≠ 0 := ha.ne'
    have hnum_ne : y + d ≠ 0 := hnum_pos.ne'
    field_simp [ha_ne, hnum_ne]
    nlinarith [hdsq]
  have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g
  rw [himg, Measure.restrict_univ] at hchg
  rw [hchg]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := mem_Ioi.mp ht
  dsimp only [φ]
  rw [smul_eq_mul, abs_of_pos (by positivity)]

/-- Inversion symmetry `t ↦ b / (a * t)` on `Ioi 0`: for any even `g : ℝ → ℝ`,
`∫ t in Ioi 0, (b / t^2) * g (a * t - b / t) = ∫ t in Ioi 0, a * g (a * t - b / t)`. -/
private lemma integral_sub_inv_symm {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (g : ℝ → ℝ) (hgeven : ∀ y, g (-y) = g y) :
    ∫ t in Set.Ioi (0 : ℝ), (b / t ^ 2) * g (a * t - b / t) =
    ∫ t in Set.Ioi (0 : ℝ), a * g (a * t - b / t) := by
  let h : ℝ → ℝ := fun u => a * g (a * u - b / u)
  -- First apply `u = (b / a) * s` (`integral_comp_mul_left_Ioi`)
  have hmul := integral_comp_mul_left_Ioi h (0 : ℝ) (show 0 < b / a by positivity)
  simp only [mul_zero, smul_eq_mul] at hmul
  -- Next apply `s = t ^ (-1 : ℝ)` (`integral_comp_rpow_Ioi`)
  have hinv := integral_comp_rpow_Ioi (fun s => h ((b / a) * s)) (p := (-1 : ℝ)) (by norm_num)
  have hcomb : ∫ t in Set.Ioi (0 : ℝ), (b / a) * (t ^ (-2 : ℝ) * h ((b / a) * t ^ (-1 : ℝ))) =
      ∫ u in Set.Ioi (0 : ℝ), h u := by
    rw [integral_const_mul]
    have h1 : (∫ t in Set.Ioi (0 : ℝ), t ^ (-2 : ℝ) * h ((b / a) * t ^ (-1 : ℝ))) =
        ∫ s in Set.Ioi (0 : ℝ), h ((b / a) * s) := by
      rw [← hinv]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      simp [smul_eq_mul]; norm_num
    rw [h1, hmul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [← hcomb]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := mem_Ioi.mp ht
  dsimp only [h]
  have hpow2 : t ^ (-2 : ℝ) = 1 / t ^ 2 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast, one_div]
  have hpow1 : t ^ (-1 : ℝ) = t⁻¹ := Real.rpow_neg_one t
  rw [hpow2, hpow1]
  have harg : a * ((b / a) * t⁻¹) - b / ((b / a) * t⁻¹) = -(a * t - b / t) := by
    field_simp [ha.ne', hb.ne', ht0.ne']; ring
  rw [harg, hgeven]
  field_simp [ha.ne', ht0.ne']

/-- Exact `I₁(a, b) = I₂(a, b) = 1` and `J₂(c₁) = 1 / c₁²` master integrals for `IG`. -/
private lemma ig_master_integrals {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => (a + b / t ^ 2) * Real.exp (-(a * t - b / t) ^ 2 / 2)) (Set.Ioi 0) volume ∧
    IntegrableOn (fun t : ℝ => (b / t ^ 2) * Real.exp (-(a * t - b / t) ^ 2 / 2)) (Set.Ioi 0) volume ∧
    IntegrableOn (fun t : ℝ => a * Real.exp (-(a * t - b / t) ^ 2 / 2)) (Set.Ioi 0) volume ∧
    (∫ t in Set.Ioi (0 : ℝ), (b / t ^ 2) * Real.exp (-(a * t - b / t) ^ 2 / 2)) = Real.sqrt (Real.pi / 2) ∧
    (∫ t in Set.Ioi (0 : ℝ), a * Real.exp (-(a * t - b / t) ^ 2 / 2)) = Real.sqrt (Real.pi / 2) := by
  let g : ℝ → ℝ := fun y => Real.exp (-y ^ 2 / 2)
  have hg_even : ∀ y, g (-y) = g y := fun y => by simp [g]
  -- Integrability of `(a + b / t^2) * exp(-(a t - b/t)^2 / 2)` on `Ioi 0`:
  -- split at `t = 1`: on `(0, 1]`, `b / t^2 * exp(-(b/(2t))^2)` bounded; on `(1, ∞)`, `exp(-a^2 t^2 / 4)` bounded.
  have h_int_sum : IntegrableOn (fun t : ℝ => (a + b / t ^ 2) * g (a * t - b / t)) (Set.Ioi 0) volume := by
    have hcomp := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2))
    -- Use `integrableOn_image_iff_integrableOn_abs_deriv_smul` or direct domination on `(0, 1]` and `(1, ∞)`.
    -- Actually, on `Ioi 0`: `∫_0^∞ (a + b/t^2) * exp(-(a t - b/t)^2 / 2) dt` is non-negative!
    -- Even better: `a * exp(...)` and `(b/t^2) * exp(...)` are each easily dominated by `exp(-a^2 t^2 / 4)` on `(1, ∞)`
    -- and by `C * t^(-2) * exp(-b^2 / (4 t^2))` on `(0, 1]` (or simply `integrableOn_Ioi` via `φ`!).
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
      (Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)).symm
    rw [hunion]
    have hmeas : AEStronglyMeasurable (fun t : ℝ => (a + b / t ^ 2) * g (a * t - b / t)) (volume.restrict (Set.Ioi 0)) := by
      have hcont : ContinuousOn (fun t : ℝ => (a + b / t ^ 2) * g (a * t - b / t)) (Set.Ioi 0) := by
        refine ContinuousOn.mul ?_ ?_
        · exact continuousOn_const.add (continuousOn_const.div (continuous_pow 2).continuousOn
            (fun t ht => pow_ne_zero 2 (mem_Ioi.mp ht).ne'))
        · exact Real.continuous_exp.comp_continuousOn
            ((((continuousOn_const.mul continuousOn_id).sub
              (continuousOn_const.div continuousOn_id (fun t ht => (mem_Ioi.mp ht).ne'))).pow 2).neg.div_const 2)
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    refine IntegrableOn.union ?_ ?_
    · -- On `(0, 1]`, `(a + b / t^2) * exp(-(a t - b/t)^2 / 2)` is bounded by a constant!
      -- Specifically: `(a t - b/t)^2 ≥ b^2/(2 t^2) - a^2 t^2 ≥ b^2/(2 t^2) - a^2`,
      -- and `(1 / t^2) * exp(-b^2 / (4 t^2)) ≤ 4 / b^2`.
      set C : ℝ := (a + 4 / b) * Real.exp (a ^ 2 / 2)
      have hdom : IntegrableOn (fun _ : ℝ => C) (Set.Ioc (0 : ℝ) 1) volume :=
        integrableOn_const (by simp)
      refine hdom.mono' (hmeas.mono_set Set.Ioc_subset_Ioi_self) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
      have ht0 : 0 < t := ht.1
      have ht1 : t ≤ 1 := ht.2
      rw [Real.norm_of_nonneg (by dsimp only [g]; positivity)]
      have hsq_ge : (a * t - b / t) ^ 2 ≥ b ^ 2 / (2 * t ^ 2) - a ^ 2 := by
        have h1 : 0 ≤ (2 * a * t - b / t) ^ 2 := sq_nonneg _
        have h2 : (a * t) ^ 2 ≤ a ^ 2 := by
          have hat_le : a * t ≤ a := by nlinarith
          have hat_nn : 0 ≤ a * t := by positivity
          nlinarith
        have h3 : (b / t) ^ 2 = b ^ 2 / t ^ 2 := div_pow b t 2
        have h4 : 2 * (a * t - b / t) ^ 2 + 2 * (a * t) ^ 2 = (b / t) ^ 2 + (2 * a * t - b / t) ^ 2 := by ring
        have h5 : b ^ 2 / (2 * t ^ 2) = (b ^ 2 / t ^ 2) / 2 := by ring
        linarith
      have hexp_le : g (a * t - b / t) ≤ Real.exp (a ^ 2 / 2) * Real.exp (-b ^ 2 / (4 * t ^ 2)) := by
        dsimp only [g]
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h5 : -(a * t - b / t) ^ 2 / 2 = -((a * t - b / t) ^ 2) / 2 := by ring
        have h6 : -b ^ 2 / (4 * t ^ 2) = -(b ^ 2 / (2 * t ^ 2)) / 2 := by ring
        linarith
      have hinv_le : (b / t ^ 2) * Real.exp (-b ^ 2 / (4 * t ^ 2)) ≤ 4 / b := by
        have h1 : b ^ 2 / (4 * t ^ 2) ≤ Real.exp (b ^ 2 / (4 * t ^ 2)) := by
          linarith [Real.add_one_le_exp (b ^ 2 / (4 * t ^ 2))]
        rw [show -b ^ 2 / (4 * t ^ 2) = -(b ^ 2 / (4 * t ^ 2)) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_le_div_iff₀ (Real.exp_pos _) hb]
        calc b / t ^ 2 * b = 4 * (b ^ 2 / (4 * t ^ 2)) := by ring
          _ ≤ 4 * Real.exp (b ^ 2 / (4 * t ^ 2)) := by linarith
      have hexp1 : Real.exp (-b ^ 2 / (4 * t ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [div_nonpos_iff]; right; exact ⟨by nlinarith, by positivity⟩)
      calc (a + b / t ^ 2) * g (a * t - b / t)
          ≤ (a + b / t ^ 2) * (Real.exp (a ^ 2 / 2) * Real.exp (-b ^ 2 / (4 * t ^ 2))) := by gcongr
        _ = Real.exp (a ^ 2 / 2) * (a * Real.exp (-b ^ 2 / (4 * t ^ 2)) +
              (b / t ^ 2) * Real.exp (-b ^ 2 / (4 * t ^ 2))) := by ring
        _ ≤ Real.exp (a ^ 2 / 2) * (a * 1 + 4 / b) := by gcongr
        _ = C := by dsimp only [C]; ring
    · -- On `(1, ∞)`, `(a + b / t^2) ≤ a + b` and `(a t - b/t)^2 ≥ a^2 t^2 / 2 - b^2`.
      set C : ℝ := (a + b) * Real.exp (b ^ 2 / 2)
      have hdom : IntegrableOn (fun t : ℝ => C * Real.exp (-(a ^ 2 / 4) * t ^ 2)) (Set.Ioi 1) volume :=
        ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < a ^ 2 / 4)).integrableOn).const_mul C
      refine hdom.mono' (hmeas.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have ht1 : 1 < t := ht
      rw [Real.norm_of_nonneg (by dsimp only [g]; positivity)]
      have hbt_le : b / t ≤ b := by rw [div_le_iff₀ (by linarith)]; nlinarith
      have hbt2_le : b / t ^ 2 ≤ b := by
        have ht2 : 1 ≤ t ^ 2 := by nlinarith
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have hsq_ge : (a * t - b / t) ^ 2 ≥ a ^ 2 * t ^ 2 / 2 - b ^ 2 := by
        have h1 : 0 ≤ (a * t - 2 * (b / t)) ^ 2 := sq_nonneg _
        have h2 : (b / t) ^ 2 ≤ b ^ 2 := by nlinarith [div_nonneg hb.le (show 0 ≤ t by linarith)]
        have h3 : 2 * (a * t - b / t) ^ 2 + 2 * (b / t) ^ 2 = (a * t) ^ 2 + (a * t - 2 * (b / t)) ^ 2 := by ring
        have h4 : (a * t) ^ 2 = a ^ 2 * t ^ 2 := by ring
        linarith
      have hexp_le : g (a * t - b / t) ≤ Real.exp (b ^ 2 / 2) * Real.exp (-(a ^ 2 / 4) * t ^ 2) := by
        dsimp only [g]; rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h5 : -(a * t - b / t) ^ 2 / 2 = -((a * t - b / t) ^ 2) / 2 := by ring
        have h6 : -(a ^ 2 / 4) * t ^ 2 = -(a ^ 2 * t ^ 2 / 2) / 2 := by ring
        linarith
      calc (a + b / t ^ 2) * g (a * t - b / t)
          ≤ (a + b) * (Real.exp (b ^ 2 / 2) * Real.exp (-(a ^ 2 / 4) * t ^ 2)) := by gcongr
        _ = C * Real.exp (-(a ^ 2 / 4) * t ^ 2) := by dsimp only [C]; ring
  have h_int_b : IntegrableOn (fun t : ℝ => (b / t ^ 2) * g (a * t - b / t)) (Set.Ioi 0) volume := by
    refine h_int_sum.mono' ?_ ?_
    · have hcont : ContinuousOn (fun t : ℝ => (b / t ^ 2) * g (a * t - b / t)) (Set.Ioi 0) :=
        (continuousOn_const.div (continuous_pow 2).continuousOn (fun t ht => pow_ne_zero 2 (mem_Ioi.mp ht).ne')).mul
          (Real.continuous_exp.comp_continuousOn
            ((((continuousOn_const.mul continuousOn_id).sub
              (continuousOn_const.div continuousOn_id (fun t ht => (mem_Ioi.mp ht).ne'))).pow 2).neg.div_const 2))
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := mem_Ioi.mp ht
      rw [Real.norm_of_nonneg (by dsimp only [g]; positivity)]
      have hge : 0 ≤ a * g (a * t - b / t) := by dsimp only [g]; positivity
      linarith
  have h_int_a : IntegrableOn (fun t : ℝ => a * g (a * t - b / t)) (Set.Ioi 0) volume := by
    refine h_int_sum.mono' ?_ ?_
    · have hcont : ContinuousOn (fun t : ℝ => a * g (a * t - b / t)) (Set.Ioi 0) :=
        continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
          ((((continuousOn_const.mul continuousOn_id).sub
            (continuousOn_const.div continuousOn_id (fun t ht => (mem_Ioi.mp ht).ne'))).pow 2).neg.div_const 2))
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := mem_Ioi.mp ht
      rw [Real.norm_of_nonneg (by dsimp only [g]; positivity)]
      have hge : 0 ≤ (b / t ^ 2) * g (a * t - b / t) := by dsimp only [g]; positivity
      linarith
  have hsum_val : ∫ t in Set.Ioi (0 : ℝ), (a + b / t ^ 2) * g (a * t - b / t) = Real.sqrt (2 * Real.pi) := by
    rw [integral_sub_inv_subst ha hb g]
    have hrew : (fun y : ℝ => g y) = (fun y : ℝ => Real.exp (-(1 / 2 : ℝ) * y ^ 2)) := by
      funext y; dsimp only [g]; congr 1; ring
    rw [hrew, integral_gaussian (1 / 2 : ℝ)]
    congr 1; ring
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), (a + b / t ^ 2) * g (a * t - b / t) =
      (∫ t in Set.Ioi (0 : ℝ), a * g (a * t - b / t)) +
      (∫ t in Set.Ioi (0 : ℝ), (b / t ^ 2) * g (a * t - b / t)) := by
    rw [← integral_add h_int_a h_int_b]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
  have hsymm := integral_sub_inv_symm ha hb g hg_even
  have hhalf : Real.sqrt (2 * Real.pi) / 2 = Real.sqrt (Real.pi / 2) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
    rw [div_eq_div_iff (by norm_num) hsq2]
    calc Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt 2
        = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt Real.pi := by ring
      _ = 2 * Real.sqrt Real.pi := by rw [Real.mul_self_sqrt (by norm_num)]
      _ = Real.sqrt Real.pi * 2 := by ring
  refine ⟨h_int_sum, h_int_b, h_int_a, by linarith, by linarith⟩

lemma integrableOn_pow_mul_igDensity {c₁ : ℝ} (hc₁ : 0 < c₁) (p : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ p * igDensity c₁ x) (Set.Ioi (0 : ℝ)) volume := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
    (Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)).symm
  rw [hunion]
  have hmeas : AEStronglyMeasurable (fun x : ℝ => x ^ p * igDensity c₁ x) (volume.restrict (Set.Ioi 0)) := by
    have hcont : ContinuousOn (fun x : ℝ => x ^ p * igDensity c₁ x) (Set.Ioi 0) := by
      unfold igDensity
      refine (continuous_pow p).continuousOn.mul (ContinuousOn.mul ?_ ?_)
      · exact continuousOn_const.div
          (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul (continuous_pow 3).continuousOn))
          (fun x hx => by have := mem_Ioi.mp hx; positivity)
      · exact Real.continuous_exp.comp_continuousOn
          ((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)).div
            (continuousOn_const.mul continuousOn_id) (fun x hx => by have := mem_Ioi.mp hx; positivity))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine IntegrableOn.union ?_ ?_
  · -- On `(0, 1]`, bounded by a constant.
    let C : ℝ := (c₁ / Real.sqrt (2 * Real.pi)) * (8 / c₁ ^ 4) * Real.exp (c₁ ^ 2)
    have hdom : IntegrableOn (fun _ : ℝ => C) (Set.Ioc (0 : ℝ) 1) volume :=
      integrableOn_const (by simp)
    refine hdom.mono' (hmeas.mono_set Set.Ioc_subset_Ioi_self) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_
    have hx0 : 0 < x := hx.1
    have hx1 : x ≤ 1 := hx.2
    unfold igDensity
    rw [Real.norm_of_nonneg (by positivity)]
    have hxp : x ^ p ≤ 1 := pow_le_one₀ hx0.le hx1
    have hsq : Real.sqrt (2 * Real.pi * x ^ 3) = Real.sqrt (2 * Real.pi) * (x * Real.sqrt x) := by
      rw [Real.sqrt_mul (by positivity), show x ^ 3 = x ^ 2 * x by ring,
        Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx0.le]
    rw [hsq]
    have hexp_le : Real.exp (-c₁ ^ 2 * (x - 1) ^ 2 / (2 * x)) ≤
        Real.exp (c₁ ^ 2) * Real.exp (-c₁ ^ 2 / (2 * x)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h2 : -c₁ ^ 2 * (x - 1) ^ 2 / (2 * x) = -c₁ ^ 2 * (x / 2) + c₁ ^ 2 - c₁ ^ 2 / (2 * x) := by
        field_simp [hx0.ne']; ring
      have h3 : -c₁ ^ 2 * (x / 2) ≤ 0 := by nlinarith [sq_nonneg c₁]
      have h4 : c₁ ^ 2 + -c₁ ^ 2 / (2 * x) = c₁ ^ 2 - c₁ ^ 2 / (2 * x) := by ring
      linarith
    have hinv_le : (1 / (x * Real.sqrt x)) * Real.exp (-c₁ ^ 2 / (2 * x)) ≤ 8 / c₁ ^ 4 := by
      have hxsq_le : x ^ 2 ≤ x * Real.sqrt x := by
        have h1 : x ≤ Real.sqrt x := by
          conv_lhs => rw [← Real.sqrt_sq hx0.le]
          exact Real.sqrt_le_sqrt (by nlinarith)
        nlinarith
      have h1 : 1 / (x * Real.sqrt x) ≤ 1 / x ^ 2 :=
        one_div_le_one_div_of_le (by positivity) hxsq_le
      have h2 : (c₁ ^ 2 / (2 * x)) ^ 2 / 2 ≤ Real.exp (c₁ ^ 2 / (2 * x)) := by
        simpa [Nat.factorial] using pow_div_factorial_le_exp (by positivity : (0 : ℝ) ≤ c₁ ^ 2 / (2 * x)) 2
      have h3 : (1 / x ^ 2) * Real.exp (-c₁ ^ 2 / (2 * x)) ≤ 8 / c₁ ^ 4 := by
        rw [show -c₁ ^ 2 / (2 * x) = -(c₁ ^ 2 / (2 * x)) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
        have h4 : (c₁ ^ 2 / (2 * x)) ^ 2 / 2 = c₁ ^ 4 / (8 * x ^ 2) := by ring
        rw [h4] at h2
        have h5 : (1 / x ^ 2) * c₁ ^ 4 = 8 * (c₁ ^ 4 / (8 * x ^ 2)) := by ring
        linarith
      exact le_trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) h3
    calc x ^ p * (c₁ / (Real.sqrt (2 * Real.pi) * (x * Real.sqrt x)) *
            Real.exp (-c₁ ^ 2 * (x - 1) ^ 2 / (2 * x)))
        ≤ 1 * (c₁ / (Real.sqrt (2 * Real.pi) * (x * Real.sqrt x)) *
            (Real.exp (c₁ ^ 2) * Real.exp (-c₁ ^ 2 / (2 * x)))) := by gcongr
      _ = (c₁ / Real.sqrt (2 * Real.pi)) *
            ((1 / (x * Real.sqrt x)) * Real.exp (-c₁ ^ 2 / (2 * x))) * Real.exp (c₁ ^ 2) := by ring
      _ ≤ (c₁ / Real.sqrt (2 * Real.pi)) * (8 / c₁ ^ 4) * Real.exp (c₁ ^ 2) := by gcongr
      _ = C := rfl
  · -- On `(1, ∞)`, exponentially decaying.
    set α : ℝ := c₁ ^ 2 / 4
    have hα_pos : 0 < α := by positivity
    set C : ℝ := (c₁ / Real.sqrt (2 * Real.pi)) * Real.exp (c₁ ^ 2) * ((p.factorial : ℝ) / α ^ p)
    have hdom : IntegrableOn (fun x : ℝ => C * Real.exp (-α * x)) (Set.Ioi 1) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα_pos) 1).const_mul C
    refine hdom.mono' (hmeas.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := by linarith
    unfold igDensity
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq : Real.sqrt (2 * Real.pi * x ^ 3) ≥ Real.sqrt (2 * Real.pi) := by
      apply Real.sqrt_le_sqrt
      have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ hx1.le
      nlinarith [Real.pi_pos]
    have hdiv_le : c₁ / Real.sqrt (2 * Real.pi * x ^ 3) ≤ c₁ / Real.sqrt (2 * Real.pi) :=
      div_le_div_of_nonneg_left hc₁.le (by positivity) hsq
    have hexp_le : Real.exp (-c₁ ^ 2 * (x - 1) ^ 2 / (2 * x)) ≤
        Real.exp (c₁ ^ 2) * Real.exp (-α * x) * Real.exp (-α * x) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h2 : -c₁ ^ 2 * (x - 1) ^ 2 / (2 * x) = -c₁ ^ 2 * (x / 2) + c₁ ^ 2 - c₁ ^ 2 / (2 * x) := by
        field_simp [hx0.ne']; ring
      have hpos_last : 0 ≤ c₁ ^ 2 / (2 * x) := by positivity
      dsimp only [α]; linarith
    have hxp_exp : x ^ p * Real.exp (-α * x) ≤ (p.factorial : ℝ) / α ^ p := by
      have h1 := pow_div_factorial_le_exp (by positivity : (0 : ℝ) ≤ α * x) p
      rw [mul_pow, div_le_iff₀ (by positivity)] at h1
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith
    calc x ^ p * (c₁ / Real.sqrt (2 * Real.pi * x ^ 3) * Real.exp (-c₁ ^ 2 * (x - 1) ^ 2 / (2 * x)))
        ≤ x ^ p * ((c₁ / Real.sqrt (2 * Real.pi)) * (Real.exp (c₁ ^ 2) * Real.exp (-α * x) * Real.exp (-α * x))) := by
          gcongr
      _ = (c₁ / Real.sqrt (2 * Real.pi)) * Real.exp (c₁ ^ 2) * (x ^ p * Real.exp (-α * x)) * Real.exp (-α * x) := by
          ring
      _ ≤ (c₁ / Real.sqrt (2 * Real.pi)) * Real.exp (c₁ ^ 2) * ((p.factorial : ℝ) / α ^ p) * Real.exp (-α * x) := by
          gcongr
      _ = C * Real.exp (-α * x) := rfl

lemma integrableOn_igDensity {c₁ : ℝ} (hc₁ : 0 < c₁) :
    IntegrableOn (fun x : ℝ => igDensity c₁ x) (Set.Ioi (0 : ℝ)) volume := by
  simpa using integrableOn_pow_mul_igDensity hc₁ 0

lemma integrableOn_mul_igDensity {c₁ : ℝ} (hc₁ : 0 < c₁) :
    IntegrableOn (fun x : ℝ => x * igDensity c₁ x) (Set.Ioi (0 : ℝ)) volume := by
  simpa using integrableOn_pow_mul_igDensity hc₁ 1

lemma igDensity_laplace_mean_var {c₁ : ℝ} (hc₁ : 0 < c₁) :
    (∀ s : ℝ, 0 ≤ s → (∫ x in Set.Ioi (0 : ℝ), igDensity c₁ x * Real.exp (-s * x)) =
      Real.exp (-c₁ ^ 2 * (Real.sqrt (1 + 2 * s / c₁ ^ 2) - 1))) ∧
    (∫ x in Set.Ioi (0 : ℝ), x * igDensity c₁ x) = 1 ∧
    (∫ x in Set.Ioi (0 : ℝ), (x - 1) ^ 2 * igDensity c₁ x) = 1 / c₁ ^ 2 := by
  have hconst_sqrt : (2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Real.pi / 2) = 1 := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
    have hsqpi : Real.sqrt Real.pi ≠ 0 := by positivity
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hsq2, hsqpi]; linarith
  refine ⟨?_, ?_, ?_⟩
  · -- Laplace transform for `s ≥ 0`
    intro s hs
    set a : ℝ := c₁ * Real.sqrt (1 + 2 * s / c₁ ^ 2)
    have ha_pos : 0 < a := by positivity
    have ha_sq : a ^ 2 = c₁ ^ 2 + 2 * s := by
      dsimp only [a]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hc₁.ne']
    have hsub := integral_comp_rpow_Ioi_of_pos (g := fun x => igDensity c₁ x * Real.exp (-s * x))
      (p := (2 : ℝ)) (by norm_num)
    rw [← hsub]
    have hrew : ∫ t in Set.Ioi (0 : ℝ), ((2 : ℝ) * t ^ ((2 : ℝ) - 1)) •
          (igDensity c₁ (t ^ (2 : ℝ)) * Real.exp (-s * t ^ (2 : ℝ))) =
        (Real.exp (-c₁ ^ 2 * (Real.sqrt (1 + 2 * s / c₁ ^ 2) - 1)) * (2 / Real.sqrt (2 * Real.pi))) *
          ∫ t in Set.Ioi (0 : ℝ), (c₁ / t ^ 2) * Real.exp (-(a * t - c₁ / t) ^ 2 / 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := mem_Ioi.mp ht
      simp only [smul_eq_mul, igDensity]
      have hpow2 : t ^ (2 : ℝ) = t ^ (2 : ℕ) := by simp
      have hpow1 : t ^ ((2 : ℝ) - 1) = t := by norm_num
      rw [hpow2, hpow1]
      have hsq3 : Real.sqrt (2 * Real.pi * (t ^ 2) ^ 3) = Real.sqrt (2 * Real.pi) * t ^ 3 := by
        rw [Real.sqrt_mul (by positivity), show (t ^ 2) ^ 3 = (t ^ 3) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      rw [hsq3]
      have hexp : Real.exp (-c₁ ^ 2 * (t ^ 2 - 1) ^ 2 / (2 * t ^ 2)) * Real.exp (-s * t ^ 2) =
          Real.exp (-c₁ ^ 2 * (Real.sqrt (1 + 2 * s / c₁ ^ 2) - 1)) *
            Real.exp (-(a * t - c₁ / t) ^ 2 / 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        have hac : a * c₁ = c₁ ^ 2 * Real.sqrt (1 + 2 * s / c₁ ^ 2) := by dsimp only [a]; ring
        have hrhs : -c₁ ^ 2 * (Real.sqrt (1 + 2 * s / c₁ ^ 2) - 1) + -(a * t - c₁ / t) ^ 2 / 2 =
            -(a * c₁) + c₁ ^ 2 - (a ^ 2 * t ^ 2 - 2 * (a * c₁) + c₁ ^ 2 / t ^ 2) / 2 := by
          have h1 : -c₁ ^ 2 * (Real.sqrt (1 + 2 * s / c₁ ^ 2) - 1) =
              -(c₁ ^ 2 * Real.sqrt (1 + 2 * s / c₁ ^ 2)) + c₁ ^ 2 := by ring
          rw [h1, ← hac]; field_simp [ht0.ne']; ring
        rw [hrhs, ha_sq]
        field_simp [ht0.ne']; ring
      calc 2 * t * (c₁ / (Real.sqrt (2 * Real.pi) * t ^ 3) *
              Real.exp (-c₁ ^ 2 * (t ^ 2 - 1) ^ 2 / (2 * t ^ 2)) * Real.exp (-s * t ^ 2))
          = (2 / Real.sqrt (2 * Real.pi)) * (c₁ / t ^ 2) *
              (Real.exp (-c₁ ^ 2 * (t ^ 2 - 1) ^ 2 / (2 * t ^ 2)) * Real.exp (-s * t ^ 2)) := by
              field_simp [ht0.ne']
        _ = Real.exp (-c₁ ^ 2 * (Real.sqrt (1 + 2 * s / c₁ ^ 2) - 1)) * (2 / Real.sqrt (2 * Real.pi)) *
              ((c₁ / t ^ 2) * Real.exp (-(a * t - c₁ / t) ^ 2 / 2)) := by rw [hexp]; ring
    rw [hrew, (ig_master_integrals ha_pos hc₁).2.2.2.1, mul_assoc, hconst_sqrt, mul_one]
  · -- Mean = 1
    have hsub := integral_comp_rpow_Ioi_of_pos (g := fun x => x * igDensity c₁ x)
      (p := (2 : ℝ)) (by norm_num)
    rw [← hsub]
    have hrew : ∫ t in Set.Ioi (0 : ℝ), ((2 : ℝ) * t ^ ((2 : ℝ) - 1)) • (t ^ (2 : ℝ) * igDensity c₁ (t ^ (2 : ℝ))) =
        (2 / Real.sqrt (2 * Real.pi)) *
          ∫ t in Set.Ioi (0 : ℝ), c₁ * Real.exp (-(c₁ * t - c₁ / t) ^ 2 / 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := mem_Ioi.mp ht
      simp only [smul_eq_mul, igDensity]
      have hpow2 : t ^ (2 : ℝ) = t ^ (2 : ℕ) := by simp
      have hpow1 : t ^ ((2 : ℝ) - 1) = t := by norm_num
      rw [hpow2, hpow1]
      have hsq3 : Real.sqrt (2 * Real.pi * (t ^ 2) ^ 3) = Real.sqrt (2 * Real.pi) * t ^ 3 := by
        rw [Real.sqrt_mul (by positivity), show (t ^ 2) ^ 3 = (t ^ 3) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      rw [hsq3]
      have hexp : -c₁ ^ 2 * (t ^ 2 - 1) ^ 2 / (2 * t ^ 2) = -(c₁ * t - c₁ / t) ^ 2 / 2 := by
        field_simp [ht0.ne']
      rw [hexp]
      field_simp [ht0.ne']
    rw [hrew, (ig_master_integrals hc₁ hc₁).2.2.2.2, hconst_sqrt]
  · -- Variance = 1 / c₁²
    have hsub := integral_comp_rpow_Ioi_of_pos (g := fun x => (x - 1) ^ 2 * igDensity c₁ x)
      (p := (2 : ℝ)) (by norm_num)
    rw [← hsub]
    let g2 : ℝ → ℝ := fun y => y ^ 2 * Real.exp (-y ^ 2 / 2)
    have hg2_even : ∀ y, g2 (-y) = g2 y := fun y => by simp [g2]
    have hrew : ∫ t in Set.Ioi (0 : ℝ), ((2 : ℝ) * t ^ ((2 : ℝ) - 1)) •
          ((t ^ (2 : ℝ) - 1) ^ 2 * igDensity c₁ (t ^ (2 : ℝ))) =
        (2 / (c₁ ^ 2 * Real.sqrt (2 * Real.pi))) *
          ∫ t in Set.Ioi (0 : ℝ), c₁ * g2 (c₁ * t - c₁ / t) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := mem_Ioi.mp ht
      simp only [smul_eq_mul, igDensity, g2]
      have hpow2 : t ^ (2 : ℝ) = t ^ (2 : ℕ) := by simp
      have hpow1 : t ^ ((2 : ℝ) - 1) = t := by norm_num
      rw [hpow2, hpow1]
      have hsq3 : Real.sqrt (2 * Real.pi * (t ^ 2) ^ 3) = Real.sqrt (2 * Real.pi) * t ^ 3 := by
        rw [Real.sqrt_mul (by positivity), show (t ^ 2) ^ 3 = (t ^ 3) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      rw [hsq3]
      have hexp : -c₁ ^ 2 * (t ^ 2 - 1) ^ 2 / (2 * t ^ 2) = -(c₁ * t - c₁ / t) ^ 2 / 2 := by
        field_simp [ht0.ne']
      rw [hexp]
      field_simp [ht0.ne', hc₁.ne']
    rw [hrew]
    -- Show `∫ t in Ioi 0, c₁ * g2 (c₁ * t - c₁ / t) = √(2 π) / 2` via `integral_sub_inv_subst` & `symm`.
    set d := c₁ / Real.sqrt 2
    have hd_pos : 0 < d := by positivity
    have h_int_a : IntegrableOn (fun t : ℝ => c₁ * g2 (c₁ * t - c₁ / t)) (Set.Ioi 0) volume := by
      have hdom := ((ig_master_integrals hd_pos hd_pos).2.2.1).const_mul (4 * Real.sqrt 2)
      refine hdom.mono' ?_ ?_
      · have hcont : ContinuousOn (fun t : ℝ => c₁ * g2 (c₁ * t - c₁ / t)) (Set.Ioi 0) :=
          continuousOn_const.mul ((((continuousOn_const.mul continuousOn_id).sub
            (continuousOn_const.div continuousOn_id (fun t ht => (mem_Ioi.mp ht).ne'))).pow 2).mul
              (Real.continuous_exp.comp_continuousOn
                ((((continuousOn_const.mul continuousOn_id).sub
                  (continuousOn_const.div continuousOn_id (fun t ht => (mem_Ioi.mp ht).ne'))).pow 2).neg.div_const 2)))
        exact hcont.aestronglyMeasurable measurableSet_Ioi
      · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := mem_Ioi.mp ht
        rw [Real.norm_of_nonneg (by dsimp only [g2]; positivity)]
        set y := c₁ * t - c₁ / t
        have hy_le : y ^ 2 * Real.exp (-y ^ 2 / 2) ≤ 4 * Real.exp (-y ^ 2 / 4) := by
          have h1 : y ^ 2 / 4 ≤ Real.exp (y ^ 2 / 4) := by linarith [Real.add_one_le_exp (y ^ 2 / 4)]
          have h2 : y ^ 2 * Real.exp (-y ^ 2 / 2) = (y ^ 2 * Real.exp (-y ^ 2 / 4)) * Real.exp (-y ^ 2 / 4) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          rw [h2]
          have h3 : y ^ 2 * Real.exp (-y ^ 2 / 4) ≤ 4 := by
            rw [show -y ^ 2 / 4 = -(y ^ 2 / 4) by ring, Real.exp_neg, ← div_eq_mul_inv,
              div_le_iff₀ (Real.exp_pos _)]
            linarith
          exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
        have hdy : -(d * t - d / t) ^ 2 / 2 = -y ^ 2 / 4 := by
          dsimp only [d, y]
          have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hsq2_ne : Real.sqrt 2 ≠ 0 := by positivity
          field_simp [hsq2_ne]; nlinarith [hsq2]
        rw [hdy]
        have hdc : 4 * Real.sqrt 2 * d = 4 * c₁ := by
          dsimp only [d]; field_simp [show Real.sqrt 2 ≠ 0 by positivity]
        calc c₁ * g2 y = c₁ * (y ^ 2 * Real.exp (-y ^ 2 / 2)) := rfl
          _ ≤ c₁ * (4 * Real.exp (-y ^ 2 / 4)) := by gcongr
          _ = 4 * Real.sqrt 2 * (d * Real.exp (-y ^ 2 / 4)) := by
              rw [show 4 * Real.sqrt 2 * (d * Real.exp (-y ^ 2 / 4)) = (4 * Real.sqrt 2 * d) * Real.exp (-y ^ 2 / 4) by ring, hdc]; ring
    have h_int_b : IntegrableOn (fun t : ℝ => (c₁ / t ^ 2) * g2 (c₁ * t - c₁ / t)) (Set.Ioi 0) volume := by
      have hdom := ((ig_master_integrals hd_pos hd_pos).2.1).const_mul (4 * Real.sqrt 2)
      refine hdom.mono' ?_ ?_
      · have hcont : ContinuousOn (fun t : ℝ => (c₁ / t ^ 2) * g2 (c₁ * t - c₁ / t)) (Set.Ioi 0) :=
          (continuousOn_const.div (continuous_pow 2).continuousOn (fun t ht => pow_ne_zero 2 (mem_Ioi.mp ht).ne')).mul
            ((((continuousOn_const.mul continuousOn_id).sub
              (continuousOn_const.div continuousOn_id (fun t ht => (mem_Ioi.mp ht).ne'))).pow 2).mul
                (Real.continuous_exp.comp_continuousOn
                  ((((continuousOn_const.mul continuousOn_id).sub
                    (continuousOn_const.div continuousOn_id (fun t ht => (mem_Ioi.mp ht).ne'))).pow 2).neg.div_const 2)))
        exact hcont.aestronglyMeasurable measurableSet_Ioi
      · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := mem_Ioi.mp ht
        rw [Real.norm_of_nonneg (by dsimp only [g2]; positivity)]
        set y := c₁ * t - c₁ / t
        have hy_le : y ^ 2 * Real.exp (-y ^ 2 / 2) ≤ 4 * Real.exp (-y ^ 2 / 4) := by
          have h1 : y ^ 2 / 4 ≤ Real.exp (y ^ 2 / 4) := by linarith [Real.add_one_le_exp (y ^ 2 / 4)]
          have h2 : y ^ 2 * Real.exp (-y ^ 2 / 2) = (y ^ 2 * Real.exp (-y ^ 2 / 4)) * Real.exp (-y ^ 2 / 4) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          rw [h2]
          have h3 : y ^ 2 * Real.exp (-y ^ 2 / 4) ≤ 4 := by
            rw [show -y ^ 2 / 4 = -(y ^ 2 / 4) by ring, Real.exp_neg, ← div_eq_mul_inv,
              div_le_iff₀ (Real.exp_pos _)]
            linarith
          exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
        have hdy : -(d * t - d / t) ^ 2 / 2 = -y ^ 2 / 4 := by
          dsimp only [d, y]
          have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hsq2_ne : Real.sqrt 2 ≠ 0 := by positivity
          field_simp [hsq2_ne]; nlinarith [hsq2]
        rw [hdy]
        have hdc : 4 * Real.sqrt 2 * (d / t ^ 2) = 4 * (c₁ / t ^ 2) := by
          dsimp only [d]; field_simp [show Real.sqrt 2 ≠ 0 by positivity, ht0.ne']
        calc (c₁ / t ^ 2) * g2 y = (c₁ / t ^ 2) * (y ^ 2 * Real.exp (-y ^ 2 / 2)) := rfl
          _ ≤ (c₁ / t ^ 2) * (4 * Real.exp (-y ^ 2 / 4)) := by gcongr
          _ = 4 * Real.sqrt 2 * ((d / t ^ 2) * Real.exp (-y ^ 2 / 4)) := by
              rw [show 4 * Real.sqrt 2 * ((d / t ^ 2) * Real.exp (-y ^ 2 / 4)) = (4 * Real.sqrt 2 * (d / t ^ 2)) * Real.exp (-y ^ 2 / 4) by ring, hdc]; ring
    have hsum_eq : ∫ t in Set.Ioi (0 : ℝ), (c₁ + c₁ / t ^ 2) * g2 (c₁ * t - c₁ / t) =
        Real.sqrt (2 * Real.pi) := by
      rw [integral_sub_inv_subst hc₁ hc₁ g2]
      exact integral_gaussian_sq_half
    have hsplit : ∫ t in Set.Ioi (0 : ℝ), (c₁ + c₁ / t ^ 2) * g2 (c₁ * t - c₁ / t) =
        (∫ t in Set.Ioi (0 : ℝ), c₁ * g2 (c₁ * t - c₁ / t)) +
        (∫ t in Set.Ioi (0 : ℝ), (c₁ / t ^ 2) * g2 (c₁ * t - c₁ / t)) := by
      rw [← integral_add h_int_a h_int_b]
      refine setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring
    have hsymm := integral_sub_inv_symm hc₁ hc₁ g2 hg2_even
    have hJ : ∫ t in Set.Ioi (0 : ℝ), c₁ * g2 (c₁ * t - c₁ / t) = Real.sqrt (2 * Real.pi) / 2 := by
      linarith
    rw [hJ]
    have hsq_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    field_simp [hc₁.ne', hsq_ne]

lemma integral_igDensity_eq_one {c₁ : ℝ} (hc₁ : 0 < c₁) :
    (∫ x in Set.Ioi (0 : ℝ), igDensity c₁ x) = 1 := by
  have h := (igDensity_laplace_mean_var hc₁).1 0 le_rfl
  simpa using h

/-! ### Part 7: `tSidePGF` geometric closed form and `χ²₁` limit -/

lemma tSidePGF_and_chi2_limit {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun θ : ℝ => tSidePGF θ (Real.exp (-s * θ ^ 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / Real.sqrt (1 + 2 * s))) ∧
    (∫ x in Set.Ioi (0 : ℝ), (1 / Real.sqrt (2 * Real.pi * x)) * Real.exp (-x / 2) * Real.exp (-s * x)) =
      1 / Real.sqrt (1 + 2 * s) := by
  constructor
  · -- Show `tSidePGF θ z = θ * G / (1 - (1 - θ) * G)` for `θ ∈ (0, 1)`, where `G = borelPGF θ z / z`.
    have hclosed : ∀ θ : ℝ, 0 < θ → θ < 1 →
        let z := Real.exp (-s * θ ^ 2)
        let G := borelPGF θ z / z
        tSidePGF θ z = θ * G / (1 - (1 - θ) * G) := by
      intro θ hθ0 hθ1 z G
      have hz0 : 0 < z := Real.exp_pos _
      have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hG_pos : 0 < G := div_pos (borelPGF_pos_and_le_one hθ0 hθ1 hz0 hz1).1 hz0
      have hG_le : G ≤ 1 := by
        dsimp only [G]
        rw [div_le_one hz0]
        unfold borelPGF
        have hs0 := summable_borelPMF_mul_pow hθ0 hθ1 hz0.le hz1 0
        simp only [pow_zero, one_mul] at hs0
        have hs1 : Summable (fun k : ℕ => borelPMF θ k) := by
          simpa using summable_borelPMF_mul_pow hθ0 hθ1 zero_le_one le_rfl 0
        have h1 : (∑' k : ℕ, borelPMF θ k * z ^ k) ≤ ∑' k : ℕ, z * borelPMF θ k := by
          refine hs0.tsum_le_tsum (fun k => ?_) (hs1.mul_left z)
          cases k with
          | zero => simp [borelPMF]
          | succ m =>
            have hbm := borelPMF_nonneg hθ1.le (m + 1)
            have hzm : z ^ m ≤ 1 := pow_le_one₀ hz0.le hz1
            rw [pow_succ']
            calc borelPMF θ (m + 1) * (z * z ^ m) ≤ borelPMF θ (m + 1) * (z * 1) := by gcongr
              _ = z * borelPMF θ (m + 1) := by ring
        rw [tsum_mul_left, tsum_borelPMF_eq_one hθ0 hθ1, mul_one] at h1
        exact h1
      let r := (1 - θ) * G
      have hr0 : 0 ≤ r := mul_nonneg (by linarith) hG_pos.le
      have hr1 : r < 1 := by dsimp only [r]; nlinarith
      unfold tSidePGF
      have hrew : (fun m : ℕ => θ * (1 - θ) ^ m * (borelPGF θ z / z) ^ (m + 1)) =
          (fun m : ℕ => (θ * G) * r ^ m) := by
        funext m; dsimp only [G, r]; rw [mul_pow, pow_succ]; ring
      rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, ← div_eq_mul_inv]
    -- Compute limit as `θ → 0⁺`.
    have hθ_mem : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < θ ∧ θ < 1 := by
      have h1 : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
      exact h1
    have hθ_lim : Tendsto (fun θ : ℝ => θ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      continuousWithinAt_id
    have hz_lim : Tendsto (fun θ : ℝ => Real.exp (-s * θ ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h1 : Tendsto (fun θ : ℝ => Real.exp (-s * θ ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-s * (0 : ℝ) ^ 2))) :=
        (Real.continuous_exp.tendsto (-s * (0 : ℝ) ^ 2)).comp ((hθ_lim.pow 2).const_mul (-s))
      rw [zero_pow (by norm_num : 2 ≠ 0), mul_zero, Real.exp_zero] at h1
      exact h1
    have hu_div_lim : Tendsto (fun θ : ℝ => (1 - borelPGF θ (Real.exp (-s * θ ^ 2))) / θ)
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (1 + 2 * s) - 1)) := by
      have hlo : Tendsto (fun θ : ℝ => Real.sqrt (1 + 2 * s) - 1 - s * θ)
          (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (1 + 2 * s) - 1)) := by
        simpa using tendsto_const_nhds.sub (hθ_lim.const_mul s)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [hθ_mem] with θ hθ
        have hsnd := (borel_scaling_sandwich hθ.1 hθ.2 hs).1
        rw [le_div_iff₀ hθ.1]; linarith
      · filter_upwards [hθ_mem] with θ hθ
        have hsnd := (borel_scaling_sandwich hθ.1 hθ.2 hs).2
        rw [div_le_iff₀ hθ.1]; linarith
    have h1mz_div_lim : Tendsto (fun θ : ℝ => (1 - Real.exp (-s * θ ^ 2)) / θ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hθ_lim.const_mul s) ?_ ?_
      · filter_upwards [hθ_mem] with θ hθ
        have he1 : Real.exp (-s * θ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        exact div_nonneg (by linarith) hθ.1.le
      · filter_upwards [hθ_mem] with θ hθ
        have he2 : 1 - Real.exp (-s * θ ^ 2) ≤ s * θ ^ 2 := by
          linarith [Real.add_one_le_exp (-s * θ ^ 2)]
        rw [div_le_iff₀ hθ.1]; nlinarith
    have hG_lim : Tendsto (fun θ : ℝ => borelPGF θ (Real.exp (-s * θ ^ 2)) / Real.exp (-s * θ ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hu_lim : Tendsto (fun θ : ℝ => 1 - borelPGF θ (Real.exp (-s * θ ^ 2))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h1 : Tendsto (fun θ : ℝ => ((1 - borelPGF θ (Real.exp (-s * θ ^ 2))) / θ) * θ)
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have h2 := hu_div_lim.mul hθ_lim
          simpa only [mul_zero] using h2
        refine h1.congr' ?_
        filter_upwards [hθ_mem] with θ hθ
        exact div_mul_cancel₀ _ hθ.1.ne'
      have hB_lim : Tendsto (fun θ : ℝ => borelPGF θ (Real.exp (-s * θ ^ 2))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have h1 : Tendsto (fun θ : ℝ => 1 - (1 - borelPGF θ (Real.exp (-s * θ ^ 2)))) (𝓝[>] (0 : ℝ)) (𝓝 (1 - 0)) :=
          (tendsto_const_nhds (x := (1 : ℝ))).sub hu_lim
        simpa only [sub_zero, sub_sub_cancel] using h1
      have hdiv : Tendsto (fun θ : ℝ => borelPGF θ (Real.exp (-s * θ ^ 2)) / Real.exp (-s * θ ^ 2))
          (𝓝[>] (0 : ℝ)) (𝓝 (1 / 1)) := hB_lim.div hz_lim one_ne_zero
      rwa [div_one] at hdiv
    have h1mG_div_lim : Tendsto
        (fun θ : ℝ => (1 - borelPGF θ (Real.exp (-s * θ ^ 2)) / Real.exp (-s * θ ^ 2)) / θ)
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (1 + 2 * s) - 1)) := by
      have h1 := (hu_div_lim.sub h1mz_div_lim).div hz_lim one_ne_zero
      rw [sub_zero, div_one] at h1
      refine h1.congr' ?_
      filter_upwards [hθ_mem] with θ hθ
      change ((1 - borelPGF θ (Real.exp (-s * θ ^ 2))) / θ - (1 - Real.exp (-s * θ ^ 2)) / θ) /
          Real.exp (-s * θ ^ 2) =
        (1 - borelPGF θ (Real.exp (-s * θ ^ 2)) / Real.exp (-s * θ ^ 2)) / θ
      have hz_ne : Real.exp (-s * θ ^ 2) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hθ.1.ne', hz_ne]; ring
    have hden_lim : Tendsto
        (fun θ : ℝ => 1 + (1 - borelPGF θ (Real.exp (-s * θ ^ 2)) / Real.exp (-s * θ ^ 2)) /
          (θ * (borelPGF θ (Real.exp (-s * θ ^ 2)) / Real.exp (-s * θ ^ 2))))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (1 + 2 * s))) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add (h1mG_div_lim.div hG_lim one_ne_zero)
      have hlim_eq : 1 + (Real.sqrt (1 + 2 * s) - 1) / 1 = Real.sqrt (1 + 2 * s) := by ring
      rw [hlim_eq] at h1
      refine h1.congr' ?_
      filter_upwards [hθ_mem] with θ _
      change 1 + ((1 - borelPGF θ (Real.exp (-s * θ ^ 2)) / Real.exp (-s * θ ^ 2)) / θ) /
          (borelPGF θ (Real.exp (-s * θ ^ 2)) / Real.exp (-s * θ ^ 2)) =
        1 + (1 - borelPGF θ (Real.exp (-s * θ ^ 2)) / Real.exp (-s * θ ^ 2)) /
          (θ * (borelPGF θ (Real.exp (-s * θ ^ 2)) / Real.exp (-s * θ ^ 2)))
      rw [div_div]
    have h2s_pos : 0 < 1 + 2 * s := by linarith
    have hinv := (tendsto_const_nhds (x := (1 : ℝ))).div hden_lim (by positivity : Real.sqrt (1 + 2 * s) ≠ 0)
    refine hinv.congr' ?_
    filter_upwards [hθ_mem] with θ hθ
    rw [hclosed θ hθ.1 hθ.2]
    let z := Real.exp (-s * θ ^ 2)
    let G := borelPGF θ z / z
    have hθ0 : 0 < θ := hθ.1
    have hz0 : 0 < z := Real.exp_pos _
    have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hG_pos : 0 < G := div_pos (borelPGF_pos_and_le_one hθ.1 hθ.2 hz0 hz1).1 hz0
    have hθG_ne : θ * G ≠ 0 := by positivity
    have hden_ne : 1 - (1 - θ) * G ≠ 0 := by
      have hG_le : G ≤ 1 := by
        dsimp only [G]; rw [div_le_one hz0]
        unfold borelPGF
        have hs0 := summable_borelPMF_mul_pow hθ.1 hθ.2 hz0.le hz1 0
        simp only [pow_zero, one_mul] at hs0
        have hs1 : Summable (fun k : ℕ => borelPMF θ k) := by
          simpa using summable_borelPMF_mul_pow hθ.1 hθ.2 zero_le_one le_rfl 0
        have h1 : (∑' k : ℕ, borelPMF θ k * z ^ k) ≤ ∑' k : ℕ, z * borelPMF θ k := by
          refine hs0.tsum_le_tsum (fun k => ?_) (hs1.mul_left z)
          cases k with
          | zero => simp [borelPMF]
          | succ m =>
            have hbm := borelPMF_nonneg hθ.2.le (m + 1)
            have hzm : z ^ m ≤ 1 := pow_le_one₀ hz0.le hz1
            rw [pow_succ']
            calc borelPMF θ (m + 1) * (z * z ^ m) ≤ borelPMF θ (m + 1) * (z * 1) := by gcongr
              _ = z * borelPMF θ (m + 1) := by ring
        rw [tsum_mul_left, tsum_borelPMF_eq_one hθ.1 hθ.2, mul_one] at h1
        exact h1
      nlinarith [hθ.1, hθ.2]
    change 1 / (1 + (1 - G) / (θ * G)) = θ * G / (1 - (1 - θ) * G)
    field_simp [hθG_ne, hden_ne]; ring
  · -- `χ²₁` Laplace integral
    have hc : 0 < (1 / 2 : ℝ) + s := by linarith
    have hsub := integral_comp_rpow_Ioi_of_pos
      (g := fun x : ℝ => (1 / Real.sqrt (2 * Real.pi * x)) * Real.exp (-x / 2) * Real.exp (-s * x))
      (p := (2 : ℝ)) (by norm_num)
    rw [← hsub]
    have hrew : ∫ t in Set.Ioi (0 : ℝ), ((2 : ℝ) * t ^ ((2 : ℝ) - 1)) •
          ((1 / Real.sqrt (2 * Real.pi * t ^ (2 : ℝ))) * Real.exp (-t ^ (2 : ℝ) / 2) *
            Real.exp (-s * t ^ (2 : ℝ))) =
        (2 / Real.sqrt (2 * Real.pi)) *
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-((1 / 2 : ℝ) + s) * t ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := mem_Ioi.mp ht
      simp only [smul_eq_mul]
      have hpow2 : t ^ (2 : ℝ) = t ^ (2 : ℕ) := by simp
      have hpow1 : t ^ ((2 : ℝ) - 1) = t := by norm_num
      rw [hpow2, hpow1, Real.sqrt_mul (by positivity), Real.sqrt_sq ht0.le]
      have hexp : Real.exp (-t ^ 2 / 2) * Real.exp (-s * t ^ 2) = Real.exp (-((1 / 2 : ℝ) + s) * t ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      calc 2 * t * (1 / (Real.sqrt (2 * Real.pi) * t) * Real.exp (-t ^ 2 / 2) * Real.exp (-s * t ^ 2))
          = (2 * t * (1 / (Real.sqrt (2 * Real.pi) * t))) * (Real.exp (-t ^ 2 / 2) * Real.exp (-s * t ^ 2)) := by ring
        _ = (2 / Real.sqrt (2 * Real.pi)) * Real.exp (-((1 / 2 : ℝ) + s) * t ^ 2) := by
            rw [hexp]; field_simp [ht0.ne']
    rw [hrew, integral_gaussian_Ioi ((1 / 2 : ℝ) + s)]
    have h2s_pos : 0 < 1 + 2 * s := by linarith
    have hrew2 : Real.pi / ((1 / 2 : ℝ) + s) = 2 * Real.pi / (1 + 2 * s) := by
      field_simp [hc.ne', h2s_pos.ne']
    rw [hrew2, Real.sqrt_div (by positivity)]
    have hsq_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    field_simp [hsq_ne]

end
end VowParallelCollision

