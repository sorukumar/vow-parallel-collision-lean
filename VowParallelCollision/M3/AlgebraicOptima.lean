/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import VowParallelCollision.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SFP Algebraic Optima, Certified Numeric Anchor, and Tree-Hit Inequalities

Proves:
- Theorem 6 (conjunct 3): exact algebraic minimum `3√6/4` of `sfpAlphaCollect c₁ 1` at `c₁ = √(2/3)`.
- Theorem 6 (conjunct 4): certified numeric anchor `sfpAlphaCollect (107/100) (220/100) < 15665/10000`.
- Elementary inequalities on `sfpTreeHitProb` used in the finite-`N` bridge and continuum limit.
-/

@[expose] public section

namespace VowParallelCollision

open scoped BigOperators Classical
noncomputable section

/-! ### Elementary identities and bounds for `sfpTreeHitProb` -/

lemma sfpTreeHitProb_eq_alt (N w K₂ k₁ k₂ : ℕ) :
    let qa : ℝ := 1 - (k₁ : ℝ) / (N : ℝ)
    let qb : ℝ := 1 - (k₂ : ℝ) / (N : ℝ)
    let qab : ℝ := 1 - ((k₁ + k₂ : ℕ) : ℝ) / (N : ℝ)
    sfpTreeHitProb N w K₂ k₁ k₂ =
      1 - qa ^ (w + K₂) - qb ^ (w + K₂) + qab ^ w * (qa ^ K₂ + qb ^ K₂ - 1) := by
  unfold sfpTreeHitProb
  simp only [pow_add]
  ring

lemma sfpTreeHitProb_le_prod {N w K₂ k₁ k₂ : ℕ} (hN : 1 ≤ N) (hk : k₁ + k₂ ≤ N) :
    let qa : ℝ := 1 - (k₁ : ℝ) / (N : ℝ)
    let qb : ℝ := 1 - (k₂ : ℝ) / (N : ℝ)
    sfpTreeHitProb N w K₂ k₁ k₂ ≤ (1 - qa ^ (w + K₂)) * (1 - qb ^ (w + K₂)) := by
  intro qa qb
  let qab : ℝ := 1 - ((k₁ + k₂ : ℕ) : ℝ) / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hqa0 : 0 ≤ qa := by
    dsimp only [qa]
    rw [sub_nonneg, div_le_one hNpos]
    exact_mod_cast (show k₁ ≤ N by omega)
  have hqa1 : qa ≤ 1 := by
    dsimp only [qa]; linarith [div_nonneg (Nat.cast_nonneg k₁) hNpos.le]
  have hqb0 : 0 ≤ qb := by
    dsimp only [qb]
    rw [sub_nonneg, div_le_one hNpos]
    exact_mod_cast (show k₂ ≤ N by omega)
  have hqb1 : qb ≤ 1 := by
    dsimp only [qb]; linarith [div_nonneg (Nat.cast_nonneg k₂) hNpos.le]
  have hqab0 : 0 ≤ qab := by
    dsimp only [qab]
    rw [sub_nonneg, div_le_one hNpos]
    exact_mod_cast hk
  have hqab_le : qab ≤ qa * qb := by
    dsimp only [qa, qb, qab]
    push_cast
    have hprod : 0 ≤ ((k₁ : ℝ) / (N : ℝ)) * ((k₂ : ℝ) / (N : ℝ)) := by positivity
    have hadd : ((k₁ : ℝ) + (k₂ : ℝ)) / (N : ℝ) = (k₁ : ℝ) / (N : ℝ) + (k₂ : ℝ) / (N : ℝ) :=
      add_div _ _ _
    rw [hadd]
    nlinarith
  have hqab_pow : qab ^ w ≤ qa ^ w * qb ^ w := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hqab0 hqab_le w
  have hqaK : qa ^ K₂ ≤ 1 := pow_le_one₀ hqa0 hqa1
  have hqbK : qb ^ K₂ ≤ 1 := pow_le_one₀ hqb0 hqb1
  have hqaK0 : 0 ≤ qa ^ K₂ := pow_nonneg hqa0 K₂
  have hqbK0 : 0 ≤ qb ^ K₂ := pow_nonneg hqb0 K₂
  have hsum_le : qa ^ K₂ + qb ^ K₂ - 1 ≤ qa ^ K₂ * qb ^ K₂ := by
    nlinarith
  have hmain : qab ^ w * (qa ^ K₂ + qb ^ K₂ - 1) ≤ qa ^ (w + K₂) * qb ^ (w + K₂) := by
    have hrew : qa ^ (w + K₂) * qb ^ (w + K₂) = (qa ^ w * qb ^ w) * (qa ^ K₂ * qb ^ K₂) := by
      simp only [pow_add]; ring
    rw [hrew]
    by_cases hsign : 0 ≤ qa ^ K₂ + qb ^ K₂ - 1
    · exact mul_le_mul hqab_pow hsum_le hsign (mul_nonneg (pow_nonneg hqa0 w) (pow_nonneg hqb0 w))
    · have hneg : qab ^ w * (qa ^ K₂ + qb ^ K₂ - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hqab0 w) (le_of_not_ge hsign)
      have hpos : 0 ≤ (qa ^ w * qb ^ w) * (qa ^ K₂ * qb ^ K₂) := by positivity
      linarith
  rw [sfpTreeHitProb_eq_alt]
  change 1 - qa ^ (w + K₂) - qb ^ (w + K₂) + qab ^ w * (qa ^ K₂ + qb ^ K₂ - 1) ≤
    (1 - qa ^ (w + K₂)) * (1 - qb ^ (w + K₂))
  nlinarith

lemma sfpTreeHitProb_nonneg {N w K₂ k₁ k₂ : ℕ} (hN : 1 ≤ N) (hk : k₁ + k₂ ≤ N) :
    0 ≤ sfpTreeHitProb N w K₂ k₁ k₂ := by
  unfold sfpTreeHitProb
  set qa : ℝ := 1 - (k₁ : ℝ) / (N : ℝ)
  set qb : ℝ := 1 - (k₂ : ℝ) / (N : ℝ)
  set qab : ℝ := 1 - ((k₁ + k₂ : ℕ) : ℝ) / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hqa0 : 0 ≤ qa := by
    dsimp only [qa]; rw [sub_nonneg, div_le_one hNpos]; exact_mod_cast (show k₁ ≤ N by omega)
  have hqa1 : qa ≤ 1 := by
    dsimp only [qa]; linarith [div_nonneg (Nat.cast_nonneg k₁) hNpos.le]
  have hqb0 : 0 ≤ qb := by
    dsimp only [qb]; rw [sub_nonneg, div_le_one hNpos]; exact_mod_cast (show k₂ ≤ N by omega)
  have hqb1 : qb ≤ 1 := by
    dsimp only [qb]; linarith [div_nonneg (Nat.cast_nonneg k₂) hNpos.le]
  have hqab0 : 0 ≤ qab := by
    dsimp only [qab]; rw [sub_nonneg, div_le_one hNpos]; exact_mod_cast hk
  have hqab_le_qa : qab ≤ qa := by
    dsimp only [qab, qa]; push_cast
    linarith [div_nonneg (Nat.cast_nonneg k₂) hNpos.le, add_div (k₁ : ℝ) (k₂ : ℝ) (N : ℝ)]
  have hqab_le_qb : qab ≤ qb := by
    dsimp only [qab, qb]; push_cast
    linarith [div_nonneg (Nat.cast_nonneg k₁) hNpos.le, add_div (k₁ : ℝ) (k₂ : ℝ) (N : ℝ)]
  have h1 : qab ^ w ≤ qb ^ w := pow_le_pow_left₀ hqab0 hqab_le_qb w
  have h2 : qab ^ w ≤ qa ^ w := pow_le_pow_left₀ hqab0 hqab_le_qa w
  have hqaK : qa ^ K₂ ≤ 1 := pow_le_one₀ hqa0 hqa1
  have hqbK : qb ^ K₂ ≤ 1 := pow_le_one₀ hqb0 hqb1
  have h3 : (qb ^ w - qab ^ w) * qb ^ K₂ ≤ qb ^ w - qab ^ w :=
    mul_le_of_le_one_right (by linarith) hqbK
  have h4 : (qa ^ w - qab ^ w) * qa ^ K₂ ≤ qa ^ w - qab ^ w :=
    mul_le_of_le_one_right (by linarith) hqaK
  -- Wait: `1 - qab^w - (qb^w - qab^w) - (qa^w - qab^w) = 1 + qab^w - qa^w - qb^w ≥ 0`
  -- by convexity/inclusion-exclusion `(1 - (1 - a)^w - (1 - b)^w + (1 - a - b)^w ≥ 0)`!
  have hinc : qa ^ w + qb ^ w ≤ 1 + qab ^ w := by
    cases w with
    | zero => simp
    | succ n =>
      have hqab_sub : qb - qab = 1 - qa := by
        dsimp only [qa, qb, qab]; push_cast; ring
      have h1mqa : 0 ≤ 1 - qa := by linarith
      have hgeom1 : qb ^ (n + 1) - qab ^ (n + 1) =
          (1 - qa) * ∑ i ∈ Finset.range (n + 1), qb ^ i * qab ^ (n - i) := by
        have h := geom_sum₂_mul qb qab (n + 1)
        simp only [Nat.add_sub_cancel, hqab_sub] at h
        linarith [mul_comm (∑ i ∈ Finset.range (n + 1), qb ^ i * qab ^ (n - i)) (1 - qa)]
      have hgeom2 : (1 : ℝ) - qa ^ (n + 1) =
          (1 - qa) * ∑ i ∈ Finset.range (n + 1), qa ^ (n - i) := by
        have h := geom_sum₂_mul (1 : ℝ) qa (n + 1)
        simp only [Nat.add_sub_cancel, one_pow, one_mul] at h
        linarith [mul_comm (∑ i ∈ Finset.range (n + 1), qa ^ (n - i)) (1 - qa)]
      have hsum_le' :
          ∑ i ∈ Finset.range (n + 1), qb ^ i * qab ^ (n - i) ≤
            ∑ i ∈ Finset.range (n + 1), qa ^ (n - i) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have h1 : qb ^ i * qab ^ (n - i) ≤ (1 : ℝ) * qa ^ (n - i) :=
          mul_le_mul (pow_le_one₀ hqb0 hqb1)
            (pow_le_pow_left₀ hqab0 hqab_le_qa (n - i))
            (pow_nonneg hqab0 _) (by norm_num)
        linarith
      have hmul' := mul_le_mul_of_nonneg_left hsum_le' h1mqa
      linarith
  linarith

lemma sfpTreeHitProb_le_one {N w K₂ k₁ k₂ : ℕ} (hN : 1 ≤ N) (hk : k₁ + k₂ ≤ N) :
    sfpTreeHitProb N w K₂ k₁ k₂ ≤ 1 := by
  have hprod := sfpTreeHitProb_le_prod (w := w) (K₂ := K₂) hN hk
  dsimp only at hprod
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hqa0 : 0 ≤ 1 - (k₁ : ℝ) / (N : ℝ) := by
    rw [sub_nonneg, div_le_one hNpos]; exact_mod_cast (show k₁ ≤ N by omega)
  have hqb0 : 0 ≤ 1 - (k₂ : ℝ) / (N : ℝ) := by
    rw [sub_nonneg, div_le_one hNpos]; exact_mod_cast (show k₂ ≤ N by omega)
  have hqa1 : 1 - (k₁ : ℝ) / (N : ℝ) ≤ 1 := by
    linarith [div_nonneg (Nat.cast_nonneg k₁) hNpos.le]
  have hqb1 : 1 - (k₂ : ℝ) / (N : ℝ) ≤ 1 := by
    linarith [div_nonneg (Nat.cast_nonneg k₂) hNpos.le]
  have h1 : 0 ≤ 1 - (1 - (k₁ : ℝ) / (N : ℝ)) ^ (w + K₂) := by
    linarith [pow_le_one₀ hqa0 hqa1 (n := w + K₂)]
  have h2 : 1 - (1 - (k₁ : ℝ) / (N : ℝ)) ^ (w + K₂) ≤ 1 := by
    linarith [pow_nonneg hqa0 (w + K₂)]
  have h3 : 1 - (1 - (k₂ : ℝ) / (N : ℝ)) ^ (w + K₂) ≤ 1 := by
    linarith [pow_nonneg hqb0 (w + K₂)]
  nlinarith

/-! ### Theorem 6 (conjunct 3): Exact algebraic minimum `3√6/4` at `c₁ = √(2/3)` -/

/-- **Theorem 6 (conjunct 3).** Exact algebraic minimum `3√6/4` of `sfpAlphaCollect c₁ 1`
achieved uniquely at `c₁ = √(2/3)`. -/
theorem sfpAlphaCollect_beta1_exact_min (c₁ : ℝ) (hc₁ : 0 < c₁) :
    3 * Real.sqrt 6 / 4 ≤ sfpAlphaCollect c₁ 1 ∧
      (sfpAlphaCollect c₁ 1 = 3 * Real.sqrt 6 / 4 ↔ c₁ = Real.sqrt (2 / 3)) := by
  set u : ℝ := Real.sqrt (1 + 2 / c₁ ^ 2)
  have hpos_arg : 0 < 1 + 2 / c₁ ^ 2 := by positivity
  have hu_sq : u ^ 2 = 1 + 2 / c₁ ^ 2 := Real.sq_sqrt hpos_arg.le
  have hu_gt1 : 1 < u := by
    have h1 : (1 : ℝ) < 1 + 2 / c₁ ^ 2 := by linarith [show (0 : ℝ) < 2 / c₁ ^ 2 by positivity]
    have h2 : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    rw [h2]
    exact Real.sqrt_lt_sqrt (by norm_num) h1
  have hu1_pos : 0 < u - 1 := by linarith
  have hphi : phiSFP (1 / c₁ ^ 2) = u - 1 := by
    unfold phiSFP
    congr 2
    ring
  have halpha_eq : sfpAlphaCollect c₁ 1 = 1 / (c₁ ^ 3 * (u - 1) ^ 2) := by
    unfold sfpAlphaCollect sfpDistYield
    rw [hphi]
    have hne1 : c₁ ≠ 0 := hc₁.ne'
    have hne2 : u - 1 ≠ 0 := hu1_pos.ne'
    field_simp [hne1, hne2]
    ring
  have halpha_pos : 0 < sfpAlphaCollect c₁ 1 := by
    rw [halpha_eq]; positivity
  have hmin_pos : 0 < 3 * Real.sqrt 6 / 4 := by positivity
  have hc1_sq_eq : 1 / c₁ ^ 2 = (u - 1) * (u + 1) / 2 := by
    have h2 : 2 / c₁ ^ 2 = 2 * (1 / c₁ ^ 2) := by ring
    nlinarith [hu_sq, h2]
  have halpha_sq : (sfpAlphaCollect c₁ 1) ^ 2 = (u + 1) ^ 3 / (8 * (u - 1)) := by
    rw [halpha_eq]
    have hne_c : c₁ ≠ 0 := hc₁.ne'
    have hne_u : u - 1 ≠ 0 := hu1_pos.ne'
    have hpow : (1 / (c₁ ^ 3 * (u - 1) ^ 2)) ^ 2 = (1 / c₁ ^ 2) ^ 3 / (u - 1) ^ 4 := by
      field_simp [hne_c, hne_u]
    rw [hpow, hc1_sq_eq]
    field_simp [hne_u]
    ring
  have hmin_sq : (3 * Real.sqrt 6 / 4) ^ 2 = 27 / 8 := by
    have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [h6]
    norm_num
  have hdiff_sq : (sfpAlphaCollect c₁ 1) ^ 2 - (3 * Real.sqrt 6 / 4) ^ 2 =
      (u - 2) ^ 2 * (u + 7) / (8 * (u - 1)) := by
    rw [halpha_sq, hmin_sq]
    have hne_u : u - 1 ≠ 0 := hu1_pos.ne'
    field_simp [hne_u]
    ring
  have hge_sq : (3 * Real.sqrt 6 / 4) ^ 2 ≤ (sfpAlphaCollect c₁ 1) ^ 2 := by
    have hnonneg : 0 ≤ (u - 2) ^ 2 * (u + 7) / (8 * (u - 1)) := by positivity
    linarith
  have hge : 3 * Real.sqrt 6 / 4 ≤ sfpAlphaCollect c₁ 1 := by
    nlinarith [sq_nonneg (sfpAlphaCollect c₁ 1 - 3 * Real.sqrt 6 / 4)]
  refine ⟨hge, ?_⟩
  constructor
  · intro heq
    have h0 : (u - 2) ^ 2 * (u + 7) / (8 * (u - 1)) = 0 := by
      rw [← hdiff_sq, heq, sub_self]
    have hnum0 : (u - 2) ^ 2 * (u + 7) = 0 := by
      have hden : 8 * (u - 1) ≠ 0 := by positivity
      exact (div_eq_zero_iff.mp h0).resolve_right hden
    have hu7 : u + 7 ≠ 0 := by linarith
    have hu2_sq : (u - 2) ^ 2 = 0 := (mul_eq_zero.mp hnum0).resolve_right hu7
    have hu2 : u = 2 := by nlinarith
    have hc1_sq : c₁ ^ 2 = 2 / 3 := by
      have h1 : 1 / c₁ ^ 2 = 3 / 2 := by rw [hc1_sq_eq, hu2]; norm_num
      have hne : c₁ ^ 2 ≠ 0 := by positivity
      field_simp [hne] at h1
      linarith
    rw [← Real.sqrt_sq hc₁.le, hc1_sq]
  · intro hc1_eq
    have hc1_sq : c₁ ^ 2 = 2 / 3 := by
      rw [hc1_eq, Real.sq_sqrt (by norm_num)]
    have hu2 : u = 2 := by
      have harg : 1 + 2 / c₁ ^ 2 = 4 := by rw [hc1_sq]; norm_num
      dsimp only [u]
      rw [harg, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq_eq : (sfpAlphaCollect c₁ 1) ^ 2 = (3 * Real.sqrt 6 / 4) ^ 2 := by
      have h0 : (sfpAlphaCollect c₁ 1) ^ 2 - (3 * Real.sqrt 6 / 4) ^ 2 = 0 := by
        rw [hdiff_sq, hu2]; ring
      linarith
    nlinarith

/-! ### Theorem 6 (conjunct 4): Certified numeric anchor at `(1.07, 2.20)` -/

/-- **Theorem 6 (conjunct 4).** Certified numeric anchor
`sfpAlphaCollect (107/100) (220/100) < 15665/10000`. -/
theorem sfpAlphaCollect_certified_bound :
    sfpAlphaCollect (107 / 100) (220 / 100) < 15665 / 10000 := by
  unfold sfpAlphaCollect sfpDistYield phiSFP
  set u : ℝ := Real.sqrt (1 + 2 * (1 / (107 / 100 : ℝ) ^ 2))
  set v : ℝ := Real.sqrt (1 + 2 * ((220 / 100 : ℝ) / (107 / 100 : ℝ) ^ 2))
  have hu_sq : u ^ 2 = 31449 / 11449 := by
    dsimp only [u]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hv_sq : v ^ 2 = 55449 / 11449 := by
    dsimp only [v]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
  have hv_nonneg : 0 ≤ v := Real.sqrt_nonneg _
  have hu_lo : (165737 / 100000 : ℝ) < u := by
    have hsq : (165737 / 100000 : ℝ) ^ 2 < u ^ 2 := by rw [hu_sq]; norm_num
    nlinarith
  have hv_lo : (220071 / 100000 : ℝ) < v := by
    have hsq : (220071 / 100000 : ℝ) ^ 2 < v ^ 2 := by rw [hv_sq]; norm_num
    nlinarith
  have hu_lt_vlo : u < 220071 / 100000 := by
    have hsq : u ^ 2 < (220071 / 100000 : ℝ) ^ 2 := by rw [hu_sq]; norm_num
    nlinarith
  have hprod_ge :
      (165737 / 100000 - 1 : ℝ) * (2 * (220071 / 100000) - 165737 / 100000 - 1) ≤
        2 * (u - 1) * (v - 1) - (u - 1) ^ 2 := by
    have hrew : 2 * (u - 1) * (v - 1) - (u - 1) ^ 2 = (u - 1) * (2 * v - u - 1) := by ring
    rw [hrew]
    have h1 : (u - 1) * (2 * (220071 / 100000) - u - 1) ≤ (u - 1) * (2 * v - u - 1) := by
      nlinarith
    have h2 :
        (165737 / 100000 - 1 : ℝ) * (2 * (220071 / 100000) - 165737 / 100000 - 1) ≤
          (u - 1) * (2 * (220071 / 100000) - u - 1) := by
      nlinarith
    linarith
  have hden_pos : 0 < 2 * ((107 / 100 : ℝ) ^ 2 / 2 * (2 * (u - 1) * (v - 1) - (u - 1) ^ 2)) := by
    nlinarith
  rw [div_lt_iff₀ hden_pos]
  nlinarith

end
end VowParallelCollision
