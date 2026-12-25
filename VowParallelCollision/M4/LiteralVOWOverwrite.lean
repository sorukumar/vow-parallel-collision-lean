/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import VowParallelCollision.Defs
public import VowParallelCollision.M1.CayleyForest
public import VowParallelCollision.M1.DPAncestorTrees
public import VowParallelCollision.M2.CycleTrappingExact
public import VowParallelCollision.M2.ParallelDPBounds
public import VowParallelCollision.M3.CondTrailWork
public import VowParallelCollision.M3.GoldenSFPLowerBound
public import VowParallelCollision.M3.JointTreeStirling
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-`N` Literal Direct-Mapped Always-Overwrite vOW 1999 Bounds (Theorem 9(i))

Proves Theorem 9(i):
1. Conditional expected trail work `expWork ≤ K * (N / d) * (1 + 2 * L / d)` via
   `condExpect_trailLen_Fcol_le`.
2. Elementary binomial tail lower bound `binom_ge_two_lower_bound`.
3. Per-good-function first-two-hits counting lower bound on `owDetects`.
4. Conditional slot-mass expectation bound `slotMass_good_half` (with explicit `w ≤ d` vs `w > d`
   case split and `Equiv.swap` boundary exit symmetry) + Markov halving on each downstream path fiber.
5. Combined `1 / 8192` finite-`N` lower bound on `pGoldOW` and `10^11 * N * √N / √w` corollary.
-/

@[expose] public section

namespace VowParallelCollision

open scoped BigOperators Classical
noncomputable section

/-! ### Part 1: Conditional expected work on `Fcol` -/

lemma ow_cond_expWork_le {N d L K : ℕ}
    (hd_lo : 8 * N ≤ d ^ 2) (hd_hi : 4 * d ≤ N) (hL : 1 ≤ L)
    (u v : Fin N) (huv : u ≠ v) (hu : d ≤ u.val) (hv : d ≤ v.val) :
    let Fcol := Finset.univ.filter (fun f : Fin N → Fin N => f u = f v)
    (∑ p ∈ Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin K → Fin N) => p.1 u = p.1 v),
      owCollectWork (d := d) (L := L) p.1 p.2) / ((Fcol.card : ℝ) * (N : ℝ) ^ K) ≤
      (K : ℝ) * ((N : ℝ) / (d : ℝ)) * (1 + 2 * (L : ℝ) / (d : ℝ)) := by
  intro Fcol
  have hN2 : 2 ≤ N := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩ |>.trans_eq (Fintype.card_fin N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hFcol_pos : (0 : ℝ) < (Fcol.card : ℝ) := by rw [card_Fcol_eq huv]; positivity
  have h1 := condExpect_trailLen_Fcol_le hd_lo hd_hi hL u v huv hu hv
  dsimp only at h1
  have hcoord : ∀ (f : Fin N → Fin N) (i : Fin K),
      ∑ x₀ : Fin K → Fin N, (trailLen d f L (x₀ i) : ℝ) =
        (N : ℝ) ^ (K - 1) * ∑ x : Fin N, (trailLen d f L x : ℝ) := by
    intro f i
    let e : (Fin K → Fin N) ≃ Fin N × (↥(Finset.univ.erase i) → Fin N) :=
      { toFun := fun x => (x i, fun j => x j.1)
        invFun := fun p j =>
          if hji : j = i then p.1
          else p.2 ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩
        left_inv := fun x => by
          funext j; by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        right_inv := fun ⟨a, g⟩ => by
          refine Prod.ext (by simp) (funext fun ⟨j, hj⟩ => ?_)
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [hji] }
    have hsum_e : ∑ x₀ : Fin K → Fin N, (trailLen d f L (x₀ i) : ℝ) =
        ∑ p : Fin N × (↥(Finset.univ.erase i) → Fin N), (trailLen d f L p.1 : ℝ) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hsum_e, Fintype.sum_prod_type_right]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
  have hsum_eq :
      (∑ p ∈ Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin K → Fin N) => p.1 u = p.1 v),
        owCollectWork (d := d) (L := L) p.1 p.2) =
      (K : ℝ) * (N : ℝ) ^ (K - 1) * ∑ f ∈ Fcol, ∑ x : Fin N, (trailLen d f L x : ℝ) := by
    have hfilt :
        Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin K → Fin N) => p.1 u = p.1 v) =
        Fcol ×ˢ (Finset.univ : Finset (Fin K → Fin N)) := by
      ext ⟨f, x⟩; simp [Fcol]
    rw [hfilt, Finset.sum_product]
    have hinner : ∀ f ∈ Fcol,
        ∑ x₀ : Fin K → Fin N, owCollectWork (d := d) (L := L) f x₀ =
        (K : ℝ) * (N : ℝ) ^ (K - 1) * ∑ x : Fin N, (trailLen d f L x : ℝ) := by
      intro f _
      unfold owCollectWork
      rw [Finset.sum_comm]
      simp_rw [hcoord f]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  rw [hsum_eq]
  cases K with
  | zero => simp
  | succ K' =>
    have hpow : (N : ℝ) ^ (K' + 1) = (N : ℝ) ^ K' * (N : ℝ) := by rw [pow_succ]
    simp only [Nat.add_sub_cancel]
    rw [hpow]
    have hrew : ((K' + 1 : ℕ) : ℝ) * (N : ℝ) ^ K' * (∑ f ∈ Fcol, ∑ x : Fin N, (trailLen d f L x : ℝ)) /
        ((Fcol.card : ℝ) * ((N : ℝ) ^ K' * (N : ℝ))) =
        ((K' + 1 : ℕ) : ℝ) * ((∑ f ∈ Fcol, ∑ x : Fin N, (trailLen d f L x : ℝ)) / ((Fcol.card : ℝ) * (N : ℝ))) := by
      have hNK : (N : ℝ) ^ K' ≠ 0 := by positivity
      field_simp [hFcol_pos.ne', hNpos.ne', hNK]
    rw [hrew, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)

/-! ### Part 2: Elementary binomial tail lower bound -/

lemma one_sub_pow_mul_quad_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    (1 - p) ^ n * (1 + (n : ℝ) * p + ((n : ℝ) * ((n : ℝ) + 1) / 2) * p ^ 2) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1mp0 : 0 ≤ 1 - p := by linarith
    have hpow0 : 0 ≤ (1 - p) ^ n := pow_nonneg h1mp0 n
    have hstep :
        (1 - p) * (1 + ((n + 1 : ℕ) : ℝ) * p + (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) * p ^ 2) ≤
        1 + (n : ℝ) * p + ((n : ℝ) * ((n : ℝ) + 1) / 2) * p ^ 2 := by
      push_cast
      have hident :
          (1 - p) * (1 + ((n : ℝ) + 1) * p + (((n : ℝ) + 1) * (((n : ℝ) + 1) + 1) / 2) * p ^ 2) =
          1 + (n : ℝ) * p + ((n : ℝ) * ((n : ℝ) + 1) / 2) * p ^ 2 -
            (((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) * p ^ 3 := by ring
      have hnn : 0 ≤ (((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) * p ^ 3 := by positivity
      linarith
    calc (1 - p) ^ (n + 1) * (1 + ((n + 1 : ℕ) : ℝ) * p + (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) * p ^ 2)
        = (1 - p) ^ n * ((1 - p) * (1 + ((n + 1 : ℕ) : ℝ) * p + (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) * p ^ 2)) := by
          rw [pow_succ]; ring
      _ ≤ (1 - p) ^ n * (1 + (n : ℝ) * p + ((n : ℝ) * ((n : ℝ) + 1) / 2) * p ^ 2) :=
          mul_le_mul_of_nonneg_left hstep hpow0
      _ ≤ 1 := ih

lemma binom_ge_two_lower_bound {K : ℕ} (hK : 2 ≤ K) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 / 2 : ℝ) * (K : ℝ) * ((K : ℝ) - 1) * p ^ 2 / (1 + (K : ℝ) * p) ^ 2 ≤
      1 - (1 - p) ^ K - (K : ℝ) * p * (1 - p) ^ (K - 1) := by
  have hK1 : 1 ≤ K := by omega
  have hq := one_sub_pow_mul_quad_le_one hp0 hp1 (K - 1)
  have hKsub : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub hK1, Nat.cast_one]
  rw [hKsub] at hq
  have hsimp : ((K : ℝ) - 1) + 1 = (K : ℝ) := by ring
  rw [hsimp] at hq
  set A : ℝ := 1 + ((K : ℝ) - 1) * p
  set B : ℝ := ((K : ℝ) - 1) * (K : ℝ) / 2 * p ^ 2
  have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hA_pos : 0 < A := by dsimp only [A]; nlinarith
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    have h1 : 0 ≤ ((K : ℝ) - 1) * (K : ℝ) / 2 := by nlinarith
    exact mul_nonneg h1 (sq_nonneg p)
  have hAB_pos : 0 < A + B := by linarith
  have hpow_le : (1 - p) ^ (K - 1) ≤ 1 / (A + B) := by
    rw [le_div_iff₀ hAB_pos]
    exact hq
  have h1m_eq : 1 - (1 - p) ^ K - (K : ℝ) * p * (1 - p) ^ (K - 1) =
      1 - (1 - p) ^ (K - 1) * A := by
    have hpowK : (1 - p) ^ K = (1 - p) ^ (K - 1) * (1 - p) := by
      conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ]
    rw [hpowK]; dsimp only [A]; ring
  rw [h1m_eq]
  have hprod_le : (1 - p) ^ (K - 1) * A ≤ A / (A + B) := by
    calc (1 - p) ^ (K - 1) * A ≤ (1 / (A + B)) * A := mul_le_mul_of_nonneg_right hpow_le hA_pos.le
      _ = A / (A + B) := by ring
  have hsub_ge : B / (A + B) ≤ 1 - (1 - p) ^ (K - 1) * A := by
    have : 1 - A / (A + B) = B / (A + B) := by field_simp [hAB_pos.ne']; ring
    linarith
  have hAB_le_sq : A + B ≤ (1 + (K : ℝ) * p) ^ 2 := by
    have hdiff : (1 + (K : ℝ) * p) ^ 2 - (A + B) =
        ((K : ℝ) + 1) * p + (K : ℝ) * ((K : ℝ) + 1) / 2 * p ^ 2 := by
      dsimp only [A, B]; ring
    have hnn : 0 ≤ ((K : ℝ) + 1) * p + (K : ℝ) * ((K : ℝ) + 1) / 2 * p ^ 2 := by positivity
    linarith
  have hB_eq : (1 / 2 : ℝ) * (K : ℝ) * ((K : ℝ) - 1) * p ^ 2 = B := by dsimp only [B]; ring
  rw [hB_eq]
  exact le_trans (div_le_div_of_nonneg_left hB_nn hAB_pos hAB_le_sq) hsub_ge

/-! ### Part 3: Per-good-function first-two-hits counting lower bound on `owDetects` -/

private lemma card_fin_subset_hits {N K : ℕ} (S : Finset (Fin N)) (I : Finset (Fin K)) :
    (Finset.univ.filter (fun x₀ : Fin K → Fin N =>
      Finset.univ.filter (fun j : Fin K => x₀ j ∈ S) = I)).card =
    S.card ^ I.card * (N - S.card) ^ (K - I.card) := by
  let Fib := Finset.univ.filter (fun x₀ : Fin K → Fin N =>
    Finset.univ.filter (fun j : Fin K => x₀ j ∈ S) = I)
  let e : ↥Fib ≃ (↥I → ↥S) × (↥(Finset.univ \ I) → ↥(Finset.univ \ S)) :=
    { toFun := fun ⟨x₀, hx⟩ =>
        have hI : Finset.univ.filter (fun j : Fin K => x₀ j ∈ S) = I := (Finset.mem_filter.mp hx).2
        (fun j => ⟨x₀ j.1, by
            have hmem : j.1 ∈ Finset.univ.filter (fun j : Fin K => x₀ j ∈ S) :=
              (Finset.ext_iff.mp hI j.1).mpr j.2
            exact (Finset.mem_filter.mp hmem).2⟩,
         fun j => ⟨x₀ j.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hS => by
            have hmem : j.1 ∈ I :=
              (Finset.ext_iff.mp hI j.1).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)
            exact (Finset.mem_sdiff.mp j.2).2 hmem⟩⟩)
      invFun := fun ⟨g₁, g₂⟩ =>
        ⟨fun j => if hj : j ∈ I then (g₁ ⟨j, hj⟩).1
          else (g₂ ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).1,
          by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hj : j ∈ I
            · simp only [hj, ↓reduceDIte, iff_true]; exact (g₁ ⟨j, hj⟩).2
            · simp only [hj, ↓reduceDIte, iff_false]
              exact (Finset.mem_sdiff.mp (g₂ ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).2).2⟩
      left_inv := fun ⟨x₀, hx⟩ => by
        apply Subtype.ext; funext j; dsimp only
        by_cases hj : j ∈ I <;> simp [hj]
      right_inv := fun ⟨g₁, g₂⟩ => by
        refine Prod.ext (funext fun ⟨j, hj⟩ => by simp [hj])
          (funext fun ⟨j, hj⟩ => by
            have hjn : j ∉ I := (Finset.mem_sdiff.mp hj).2
            simp [hjn]) }
  have hc := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
    Finset.card_sdiff_of_subset (Finset.subset_univ I),
    Finset.card_sdiff_of_subset (Finset.subset_univ S),
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hc
  exact hc

private lemma card_fin_subset_hits_goodPair {N K : ℕ} {S T₁ T₂ : Finset (Fin N)}
    (hT₁ : T₁ ⊆ S) (hT₂ : T₂ ⊆ S) (hdisj : Disjoint T₁ T₂)
    {I : Finset (Fin K)} {i₁ i₂ : Fin K} (hi₁ : i₁ ∈ I) (hi₂ : i₂ ∈ I) (hne : i₁ ≠ i₂) :
    ((Finset.univ.filter (fun x₀ : Fin K → Fin N =>
      Finset.univ.filter (fun j : Fin K => x₀ j ∈ S) = I)).filter
      (fun x₀ => (x₀ i₁ ∈ T₁ ∧ x₀ i₂ ∈ T₂) ∨ (x₀ i₁ ∈ T₂ ∧ x₀ i₂ ∈ T₁))).card =
    2 * T₁.card * T₂.card * S.card ^ (I.card - 2) * (N - S.card) ^ (K - I.card) := by
  let Fib := (Finset.univ.filter (fun x₀ : Fin K → Fin N =>
    Finset.univ.filter (fun j : Fin K => x₀ j ∈ S) = I)).filter
    (fun x₀ => (x₀ i₁ ∈ T₁ ∧ x₀ i₂ ∈ T₂) ∨ (x₀ i₁ ∈ T₂ ∧ x₀ i₂ ∈ T₁))
  let Irest := (I.erase i₁).erase i₂
  let PairSet := (T₁ ×ˢ T₂) ∪ (T₂ ×ˢ T₁)
  have hPair_disj : Disjoint (T₁ ×ˢ T₂) (T₂ ×ˢ T₁) := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1
  have hPair_card : PairSet.card = 2 * T₁.card * T₂.card := by
    rw [Finset.card_union_of_disjoint hPair_disj, Finset.card_product, Finset.card_product]
    ring
  have hi₂_er : i₂ ∈ I.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, hi₂⟩
  have hIrest_card : Irest.card = I.card - 2 := by
    rw [Finset.card_erase_of_mem hi₂_er, Finset.card_erase_of_mem hi₁]; omega
  let e : ↥Fib ≃ ↥PairSet × (↥Irest → ↥S) × (↥(Finset.univ \ I) → ↥(Finset.univ \ S)) :=
    { toFun := fun ⟨x₀, hx⟩ =>
        have hx1 := (Finset.mem_filter.mp hx).1
        have hI : Finset.univ.filter (fun j : Fin K => x₀ j ∈ S) = I := (Finset.mem_filter.mp hx1).2
        have hpair : (x₀ i₁, x₀ i₂) ∈ PairSet := by
          rcases (Finset.mem_filter.mp hx).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h1, h2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨h1, h2⟩)
        (⟨(x₀ i₁, x₀ i₂), hpair⟩,
         fun j => ⟨x₀ j.1, by
            have hjI : j.1 ∈ I := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase j.2)
            have hmem : j.1 ∈ Finset.univ.filter (fun j : Fin K => x₀ j ∈ S) :=
              (Finset.ext_iff.mp hI j.1).mpr hjI
            exact (Finset.mem_filter.mp hmem).2⟩,
         fun j => ⟨x₀ j.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hS => by
            have hmem : j.1 ∈ I :=
              (Finset.ext_iff.mp hI j.1).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)
            exact (Finset.mem_sdiff.mp j.2).2 hmem⟩⟩)
      invFun := fun ⟨⟨⟨a, b⟩, hab⟩, g₁, g₂⟩ =>
        ⟨fun j =>
          if h1 : j = i₁ then a
          else if h2 : j = i₂ then b
          else if hj : j ∈ I then (g₁ ⟨j, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hj⟩⟩⟩).1
          else (g₂ ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).1,
          by
            have haS : a ∈ S := by
              rcases Finset.mem_union.mp hab with h | h
              · exact hT₁ (Finset.mem_product.mp h).1
              · exact hT₂ (Finset.mem_product.mp h).1
            have hbS : b ∈ S := by
              rcases Finset.mem_union.mp hab with h | h
              · exact hT₂ (Finset.mem_product.mp h).2
              · exact hT₁ (Finset.mem_product.mp h).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases h1 : j = i₁
              · subst h1; simp [haS, hi₁]
              · by_cases h2 : j = i₂
                · subst h2; simp [h1, hbS, hi₂]
                · by_cases hj : j ∈ I
                  · simp only [h1, h2, hj, ↓reduceDIte, iff_true]
                    exact (g₁ ⟨j, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hj⟩⟩⟩).2
                  · simp only [h1, h2, hj, ↓reduceDIte, iff_false]
                    exact (Finset.mem_sdiff.mp (g₂ ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).2).2
            · simp only [↓reduceDIte, hne.symm]
              rcases Finset.mem_union.mp hab with h | h
              · exact Or.inl (Finset.mem_product.mp h)
              · exact Or.inr (Finset.mem_product.mp h)⟩
      left_inv := fun ⟨x₀, _⟩ => by
        apply Subtype.ext; funext j; dsimp only
        by_cases h1 : j = i₁
        · subst h1; simp
        · by_cases h2 : j = i₂
          · subst h2; simp [h1]
          · by_cases hj : j ∈ I <;> simp [h1, h2, hj]
      right_inv := fun ⟨⟨⟨a, b⟩, hab⟩, g₁, g₂⟩ => by
        refine Prod.ext (Subtype.ext (Prod.ext (by simp) (by simp [hne.symm])))
          (Prod.ext (funext fun ⟨j, hj⟩ => ?_) (funext fun ⟨j, hj⟩ => ?_))
        · have h2 : j ≠ i₂ := (Finset.mem_erase.mp hj).1
          have h1 : j ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have hjI : j ∈ I := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj)
          simp [h1, h2, hjI]
        · have hjn : j ∉ I := (Finset.mem_sdiff.mp hj).2
          have h1 : j ≠ i₁ := fun h => hjn (h ▸ hi₁)
          have h2 : j ≠ i₂ := fun h => hjn (h ▸ hi₂)
          simp [h1, h2, hjn] }
  have hc := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, hPair_card,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_coe, hIrest_card,
    Finset.card_sdiff_of_subset (Finset.subset_univ I),
    Finset.card_sdiff_of_subset (Finset.subset_univ S),
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hc
  rw [hc]; ring

lemma ow_given_good_f_lower_bound {N d L w K : ℕ}
    (hw : 1 ≤ w) (hK : 2 ≤ K) (hd1 : 1 ≤ d) (hN1 : 1 ≤ N)
    {u v : Fin N} {f : Fin N → Fin N} {dstar : Fin N}
    {T₁ T₂ S_all : Finset (Fin N)}
    (hT₁_sub : T₁ ⊆ S_all) (hT₂_sub : T₂ ⊆ S_all) (hdisj : Disjoint T₁ T₂)
    (hT₁_sz : (N : ℝ) ^ 2 / (8 * (d : ℝ) ^ 2) ≤ (T₁.card : ℝ))
    (hT₂_sz : (N : ℝ) ^ 2 / (8 * (d : ℝ) ^ 2) ≤ (T₂.card : ℝ))
    (hS_ub : (S_all.card : ℝ) / (N : ℝ) ≤ 2 / (w : ℝ) + 20 * (N : ℝ) / (d : ℝ) ^ 2)
    (hcol : ∀ x ∈ T₁, ∀ z ∈ T₂, trailsCollideAt d L f x z u v ∧
      f^[trailLen d f L x] x = dstar ∧ f^[trailLen d f L z] z = dstar)
    (hslot : ∀ x : Fin N, trailHitsDP d L f x →
      (f^[trailLen d f L x] x).val % w = dstar.val % w → x ∈ S_all) :
    ((K : ℝ) * ((K : ℝ) - 1) * ((N : ℝ) / (8 * (d : ℝ) ^ 2)) ^ 2 /
      (1 + (K : ℝ) * (2 / (w : ℝ) + 20 * (N : ℝ) / (d : ℝ) ^ 2)) ^ 2) * (N : ℝ) ^ K ≤
      ((Finset.univ.filter (fun x₀ : Fin K → Fin N =>
        owDetects (d := d) (L := L) (w := w) f x₀ u v)).card : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  have hwpos : (0 : ℝ) < (w : ℝ) := by positivity
  have hS_pos : 0 < S_all.card := by
    have hT1_pos : (0 : ℝ) < (T₁.card : ℝ) := lt_of_lt_of_le (by positivity) hT₁_sz
    have : 0 < T₁.card := Nat.cast_pos.mp hT1_pos
    exact lt_of_lt_of_le this (Finset.card_le_card hT₁_sub)
  have hS_le_N : S_all.card ≤ N := by simpa using Finset.card_le_univ S_all
  let BigIdx : Finset (Finset (Fin K)) := Finset.univ.filter (fun I : Finset (Fin K) => 2 ≤ I.card)
  let Fib (I : Finset (Fin K)) : Finset (Fin K → Fin N) :=
    Finset.univ.filter (fun x₀ : Fin K → Fin N => Finset.univ.filter (fun j : Fin K => x₀ j ∈ S_all) = I)
  let GoodFib (I : Finset (Fin K)) : Finset (Fin K → Fin N) :=
    if hI : 2 ≤ I.card then
      let i₁ := I.min' (Finset.card_pos.mp (by omega))
      let i₂ := (I.erase i₁).min' (Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.min'_mem I _)]; omega))
      (Fib I).filter (fun x₀ => (x₀ i₁ ∈ T₁ ∧ x₀ i₂ ∈ T₂) ∨ (x₀ i₁ ∈ T₂ ∧ x₀ i₂ ∈ T₁))
    else ∅
  have hGood_sub : BigIdx.biUnion GoodFib ⊆
      Finset.univ.filter (fun x₀ : Fin K → Fin N => owDetects (d := d) (L := L) (w := w) f x₀ u v) := by
    intro x₀ hx₀
    obtain ⟨I, hI_mem, hx₀_fib⟩ := Finset.mem_biUnion.mp hx₀
    have hI2 : 2 ≤ I.card := (Finset.mem_filter.mp hI_mem).2
    dsimp only [GoodFib] at hx₀_fib
    simp only [hI2, ↓reduceDIte] at hx₀_fib
    let i₁ := I.min' (Finset.card_pos.mp (by omega))
    let i₂ := (I.erase i₁).min' (Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.min'_mem I _)]; omega))
    have hi₁_mem : i₁ ∈ I := Finset.min'_mem I _
    have hi₂_er : i₂ ∈ I.erase i₁ := Finset.min'_mem (I.erase i₁) _
    have hi₂_mem : i₂ ∈ I := Finset.mem_of_mem_erase hi₂_er
    have hi₁₂_ne : i₁ ≠ i₂ := (Finset.mem_erase.mp hi₂_er).1.symm
    have hi₁_le_i₂ : i₁ ≤ i₂ := Finset.min'_le I i₂ hi₂_mem
    have hi₁_lt_i₂ : i₁ < i₂ := lt_of_le_of_ne hi₁_le_i₂ hi₁₂_ne
    have hI_eq : Finset.univ.filter (fun j : Fin K => x₀ j ∈ S_all) = I :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hx₀_fib).1).2
    have hpair := (Finset.mem_filter.mp hx₀_fib).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i₁, i₂, hi₁_lt_i₂, ?_, ?_⟩
    · rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (hcol _ h1 _ h2).1
      · exact Or.inr (trailsCollideAt_symm.mpr (hcol _ h2 _ h1).1)
    · intro j hj1 hj2 hhit heq_mod
      have hdp_i₁ : f^[trailLen d f L (x₀ i₁)] (x₀ i₁) = dstar := by
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (hcol _ h1 _ h2).2.1
        · exact (hcol _ h2 _ h1).2.2
      rw [hdp_i₁] at heq_mod
      have hj_S : x₀ j ∈ S_all := hslot (x₀ j) hhit heq_mod
      have hj_I : j ∈ I := hI_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_S⟩
      have hj_er : j ∈ I.erase i₁ := Finset.mem_erase.mpr ⟨ne_of_gt hj1, hj_I⟩
      have hi₂_le_j : i₂ ≤ j := Finset.min'_le (I.erase i₁) j hj_er
      exact not_le_of_gt hj2 hi₂_le_j
  have hdisj_G : Set.PairwiseDisjoint (BigIdx : Set (Finset (Fin K))) GoodFib := by
    intro I₁ _ I₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x₀ h1 h2
    dsimp only [GoodFib] at h1 h2
    split_ifs at h1 h2 with hI1 hI2 hI2
    · have e1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have e2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      exact hne (e1.symm.trans e2)
    · simp at h2
    · simp at h1
    · simp at h1
  have hgood_rel : ∀ I ∈ BigIdx,
      (GoodFib I).card * S_all.card ^ 2 = 2 * T₁.card * T₂.card * (Fib I).card := by
    intro I hI
    have hI2 : 2 ≤ I.card := (Finset.mem_filter.mp hI).2
    dsimp only [GoodFib]
    simp only [hI2, ↓reduceDIte]
    let i₁ := I.min' (Finset.card_pos.mp (by omega))
    let i₂ := (I.erase i₁).min' (Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.min'_mem I _)]; omega))
    have hi₁_mem : i₁ ∈ I := Finset.min'_mem I _
    have hi₂_er : i₂ ∈ I.erase i₁ := Finset.min'_mem (I.erase i₁) _
    have hi₂_mem : i₂ ∈ I := Finset.mem_of_mem_erase hi₂_er
    have hi₁₂_ne : i₁ ≠ i₂ := (Finset.mem_erase.mp hi₂_er).1.symm
    rw [card_fin_subset_hits_goodPair hT₁_sub hT₂_sub hdisj hi₁_mem hi₂_mem hi₁₂_ne,
      card_fin_subset_hits S_all I]
    have hpow : S_all.card ^ (I.card - 2) * S_all.card ^ 2 = S_all.card ^ I.card := by
      rw [← pow_add, Nat.sub_add_cancel hI2]
    calc 2 * T₁.card * T₂.card * S_all.card ^ (I.card - 2) * (N - S_all.card) ^ (K - I.card) * S_all.card ^ 2
        = 2 * T₁.card * T₂.card * (S_all.card ^ (I.card - 2) * S_all.card ^ 2) * (N - S_all.card) ^ (K - I.card) := by ring
      _ = 2 * T₁.card * T₂.card * (S_all.card ^ I.card * (N - S_all.card) ^ (K - I.card)) := by rw [hpow]; ring
  -- Total count of `x₀` with `2 ≤ |{j | x₀ j ∈ S_all}|`:
  have hsum_Fib : (∑ I ∈ BigIdx, (Fib I).card : ℝ) =
      (N : ℝ) ^ K * (1 - (1 - (S_all.card : ℝ) / (N : ℝ)) ^ K -
        (K : ℝ) * ((S_all.card : ℝ) / (N : ℝ)) * (1 - (S_all.card : ℝ) / (N : ℝ)) ^ (K - 1)) := by
    -- Partition `univ : Finset (Fin K → Fin N)` into `|I| = 0`, `|I| = 1`, and `|I| ≥ 2`.
    have htot_part :
        (Finset.univ : Finset (Fin K → Fin N)).card =
        ∑ I : Finset (Fin K), (Fib I).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun x₀ : Fin K → Fin N =>
        Finset.univ.filter (fun j : Fin K => x₀ j ∈ S_all)) (fun _ _ => Finset.mem_univ _)]
    let ZeroIdx : Finset (Finset (Fin K)) := {∅}
    let OneIdx : Finset (Finset (Fin K)) := Finset.univ.image (fun i : Fin K => ({i} : Finset (Fin K)))
    have hsplit : (Finset.univ : Finset (Finset (Fin K))) = ZeroIdx ∪ (OneIdx ∪ BigIdx) := by
      ext I
      simp only [ZeroIdx, OneIdx, BigIdx, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_filter, true_and, true_iff]
      rcases Nat.lt_or_ge I.card 2 with hlt | hge
      · interval_cases hc : I.card
        · exact Or.inl (Finset.card_eq_zero.mp hc)
        · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
          exact Or.inr (Or.inl ⟨i, hi.symm⟩)
      · exact Or.inr (Or.inr hge)
    have hd0 : Disjoint ZeroIdx (OneIdx ∪ BigIdx) := by
      rw [Finset.disjoint_left]; intro I h0 h12
      rw [Finset.mem_singleton] at h0; subst h0
      rcases Finset.mem_union.mp h12 with h1 | h2
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
        exact Finset.singleton_ne_empty i hi
      · have := (Finset.mem_filter.mp h2).2; simp at this
    have hd12 : Disjoint OneIdx BigIdx := by
      rw [Finset.disjoint_left]; intro I h1 h2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      have := (Finset.mem_filter.mp h2).2; simp at this
    rw [hsplit, Finset.sum_union hd0, Finset.sum_union hd12] at htot_part
    have hsum0 : ∑ I ∈ ZeroIdx, (Fib I).card = (N - S_all.card) ^ K := by
      simp [ZeroIdx, Fib, card_fin_subset_hits]
    have hsum1 : ∑ I ∈ OneIdx, (Fib I).card = K * S_all.card * (N - S_all.card) ^ (K - 1) := by
      rw [Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
      have hcard1 : ∀ i : Fin K, (Fib {i}).card = S_all.card * (N - S_all.card) ^ (K - 1) := fun i => by
        dsimp only [Fib]; rw [card_fin_subset_hits, Finset.card_singleton, pow_one]
      simp_rw [hcard1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hsum0, hsum1,
      ← add_assoc] at htot_part
    have hnat : (∑ I ∈ BigIdx, (Fib I).card : ℝ) =
        (N : ℝ) ^ K - ((N - S_all.card : ℕ) : ℝ) ^ K -
          (K : ℝ) * (S_all.card : ℝ) * ((N - S_all.card : ℕ) : ℝ) ^ (K - 1) := by
      have hr : (N : ℝ) ^ K = ((N - S_all.card : ℕ) : ℝ) ^ K +
          (K : ℝ) * (S_all.card : ℝ) * ((N - S_all.card : ℕ) : ℝ) ^ (K - 1) +
          ∑ I ∈ BigIdx, ((Fib I).card : ℝ) := by exact_mod_cast htot_part
      linarith
    rw [hnat]
    have hsub_r : 1 - (S_all.card : ℝ) / (N : ℝ) = ((N - S_all.card : ℕ) : ℝ) / (N : ℝ) := by
      rw [Nat.cast_sub hS_le_N]; field_simp [hNpos.ne']
    rw [hsub_r, div_pow, div_pow]
    have hNK : (N : ℝ) ^ K = (N : ℝ) * (N : ℝ) ^ (K - 1) := by
      conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
    have hNpow_ne : (N : ℝ) ^ K ≠ 0 := by positivity
    have hNpow1_ne : (N : ℝ) ^ (K - 1) ≠ 0 := by positivity
    have htermA : (N : ℝ) ^ K * (((N - S_all.card : ℕ) : ℝ) ^ K / (N : ℝ) ^ K) =
        ((N - S_all.card : ℕ) : ℝ) ^ K := by
      rw [mul_div_cancel₀ _ hNpow_ne]
    have htermB : (N : ℝ) ^ K *
        ((K : ℝ) * ((S_all.card : ℝ) / (N : ℝ)) * (((N - S_all.card : ℕ) : ℝ) ^ (K - 1) / (N : ℝ) ^ (K - 1))) =
        (K : ℝ) * (S_all.card : ℝ) * ((N - S_all.card : ℕ) : ℝ) ^ (K - 1) := by
      rw [hNK]
      calc (N : ℝ) * (N : ℝ) ^ (K - 1) *
            ((K : ℝ) * ((S_all.card : ℝ) / (N : ℝ)) * (((N - S_all.card : ℕ) : ℝ) ^ (K - 1) / (N : ℝ) ^ (K - 1)))
          = (K : ℝ) * ((N : ℝ) * ((S_all.card : ℝ) / (N : ℝ))) *
              ((N : ℝ) ^ (K - 1) * (((N - S_all.card : ℕ) : ℝ) ^ (K - 1) / (N : ℝ) ^ (K - 1))) := by ring
        _ = (K : ℝ) * (S_all.card : ℝ) * ((N - S_all.card : ℕ) : ℝ) ^ (K - 1) := by
            rw [mul_div_cancel₀ _ hNpos.ne', mul_div_cancel₀ _ hNpow1_ne]
    rw [mul_sub, mul_sub, mul_one, htermA, htermB]
  have hcard_ge :
      (∑ I ∈ BigIdx, (GoodFib I).card : ℝ) ≤
      ((Finset.univ.filter (fun x₀ : Fin K → Fin N =>
        owDetects (d := d) (L := L) (w := w) f x₀ u v)).card : ℝ) := by
    have h1 := Finset.card_le_card hGood_sub
    rw [Finset.card_biUnion hdisj_G] at h1
    exact_mod_cast h1
  have hsum_rel_r :
      (∑ I ∈ BigIdx, ((GoodFib I).card : ℝ)) * (S_all.card : ℝ) ^ 2 =
      2 * (T₁.card : ℝ) * (T₂.card : ℝ) * (∑ I ∈ BigIdx, ((Fib I).card : ℝ)) := by
    have hnat : (∑ I ∈ BigIdx, (GoodFib I).card) * S_all.card ^ 2 =
        2 * T₁.card * T₂.card * (∑ I ∈ BigIdx, (Fib I).card) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl hgood_rel
    exact_mod_cast hnat
  set p : ℝ := (S_all.card : ℝ) / (N : ℝ)
  have hp0 : 0 < p := by dsimp only [p]; positivity
  have hp1 : p ≤ 1 := by dsimp only [p]; rw [div_le_one hNpos]; exact_mod_cast hS_le_N
  have hbin := binom_ge_two_lower_bound hK hp0.le hp1
  have hS_ne : (S_all.card : ℝ) ^ 2 ≠ 0 := by positivity
  have hgood_ge_p :
      ((K : ℝ) * ((K : ℝ) - 1) * ((T₁.card : ℝ) / (N : ℝ)) * ((T₂.card : ℝ) / (N : ℝ)) /
        (1 + (K : ℝ) * p) ^ 2) * (N : ℝ) ^ K ≤
      ∑ I ∈ BigIdx, ((GoodFib I).card : ℝ) := by
    have hdiv : ∑ I ∈ BigIdx, ((GoodFib I).card : ℝ) =
        (2 * (T₁.card : ℝ) * (T₂.card : ℝ) / (S_all.card : ℝ) ^ 2) *
          (∑ I ∈ BigIdx, ((Fib I).card : ℝ)) := by
      rw [div_mul_eq_mul_div, eq_div_iff hS_ne]; exact hsum_rel_r
    rw [hdiv, hsum_Fib]
    have h1 := mul_le_mul_of_nonneg_left hbin (show 0 ≤ 2 * (T₁.card : ℝ) * (T₂.card : ℝ) / (S_all.card : ℝ) ^ 2 * (N : ℝ) ^ K by positivity)
    refine le_trans (le_of_eq ?_) (le_trans h1 (le_of_eq (by ring)))
    dsimp only [p]
    have h1Kp : 1 + (K : ℝ) * ((S_all.card : ℝ) / (N : ℝ)) ≠ 0 := by positivity
    field_simp [hNpos.ne', hS_ne, h1Kp]
  refine le_trans ?_ (le_trans hgood_ge_p hcard_ge)
  have ha_ge : (N : ℝ) / (8 * (d : ℝ) ^ 2) ≤ (T₁.card : ℝ) / (N : ℝ) := by
    have h := div_le_div_of_nonneg_right hT₁_sz hNpos.le
    refine le_trans (le_of_eq ?_) h; field_simp [hNpos.ne', hdpos.ne']
  have hb_ge : (N : ℝ) / (8 * (d : ℝ) ^ 2) ≤ (T₂.card : ℝ) / (N : ℝ) := by
    have h := div_le_div_of_nonneg_right hT₂_sz hNpos.le
    refine le_trans (le_of_eq ?_) h; field_simp [hNpos.ne', hdpos.ne']
  have hden_le : (1 + (K : ℝ) * p) ^ 2 ≤
      (1 + (K : ℝ) * (2 / (w : ℝ) + 20 * (N : ℝ) / (d : ℝ) ^ 2)) ^ 2 := by
    have h1 : 1 + (K : ℝ) * p ≤ 1 + (K : ℝ) * (2 / (w : ℝ) + 20 * (N : ℝ) / (d : ℝ) ^ 2) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hS_ub (Nat.cast_nonneg K)) 1 |>.trans_eq (by ring)
        |>.trans' (le_of_eq (by ring))
    have h2 : 0 ≤ 1 + (K : ℝ) * p := add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg K) hp0.le)
    rw [sq, sq]; exact mul_self_le_mul_self h2 h1
  have hnum_le :
      (K : ℝ) * ((K : ℝ) - 1) * ((N : ℝ) / (8 * (d : ℝ) ^ 2)) ^ 2 ≤
      (K : ℝ) * ((K : ℝ) - 1) * ((T₁.card : ℝ) / (N : ℝ)) * ((T₂.card : ℝ) / (N : ℝ)) := by
    have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hKK1 : 0 ≤ (K : ℝ) * ((K : ℝ) - 1) := mul_nonneg (Nat.cast_nonneg K) (by linarith)
    have hprod : ((N : ℝ) / (8 * (d : ℝ) ^ 2)) ^ 2 ≤ ((T₁.card : ℝ) / (N : ℝ)) * ((T₂.card : ℝ) / (N : ℝ)) := by
      rw [sq]; exact mul_le_mul ha_ge hb_ge (by positivity) (by positivity)
    rw [mul_assoc ((K : ℝ) * ((K : ℝ) - 1))]
    exact mul_le_mul_of_nonneg_left hprod hKK1
  have hfrac_le :
      (K : ℝ) * ((K : ℝ) - 1) * ((N : ℝ) / (8 * (d : ℝ) ^ 2)) ^ 2 /
        (1 + (K : ℝ) * (2 / (w : ℝ) + 20 * (N : ℝ) / (d : ℝ) ^ 2)) ^ 2 ≤
      (K : ℝ) * ((K : ℝ) - 1) * ((T₁.card : ℝ) / (N : ℝ)) * ((T₂.card : ℝ) / (N : ℝ)) /
        (1 + (K : ℝ) * p) ^ 2 := by
    have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hKK1 : 0 ≤ (K : ℝ) * ((K : ℝ) - 1) := mul_nonneg (Nat.cast_nonneg K) (by linarith)
    have hnum_nn : 0 ≤ (K : ℝ) * ((K : ℝ) - 1) * ((N : ℝ) / (8 * (d : ℝ) ^ 2)) ^ 2 :=
      mul_nonneg hKK1 (sq_nonneg _)
    have hden1_pos : 0 < (1 + (K : ℝ) * p) ^ 2 :=
      sq_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Nat.cast_nonneg K) hp0.le))
    exact le_trans (div_le_div_of_nonneg_left hnum_nn hden1_pos hden_le)
      (div_le_div_of_nonneg_right hnum_le hden1_pos.le)
  exact mul_le_mul_of_nonneg_right hfrac_le (pow_nonneg hNpos.le K)

/-! ### Part 4: Slot-mass symmetry bound and Markov halving on each downstream path fiber -/

/-- Exact count of OTHER distinguished points in the same `mod w` slot as `dstar`,
with explicit `w ≤ d` vs `w > d` case split. -/
private lemma card_other_dp_in_slot_le {N d w : ℕ} (hd1 : 1 ≤ d) (_hdN : d ≤ N) (_hw : 1 ≤ w)
    (dstar : Fin N) (hdstar : dstar ∈ dpSet N d) :
    (((dpSet N d).erase dstar).filter (fun z : Fin N => z.val % w = dstar.val % w)).card ≤ (d - 1) / w := by
  let Same := (dpSet N d).filter (fun z : Fin N => z.val % w = dstar.val % w)
  let Other := ((dpSet N d).erase dstar).filter (fun z : Fin N => z.val % w = dstar.val % w)
  have hOther_eq : Other = Same.erase dstar := by
    ext z; simp only [Other, Same, Finset.mem_filter, Finset.mem_erase]; tauto
  have hdstar_mem : dstar ∈ Same := Finset.mem_filter.mpr ⟨hdstar, rfl⟩
  change Other.card ≤ (d - 1) / w
  by_cases hwd : w ≤ d
  · -- Case `w ≤ d`: map `z ∈ Same` injectively via `z ↦ z.val / w ∈ Finset.range ((d - 1) / w + 1)`.
    have hinj : Set.InjOn (fun z : Fin N => z.val / w) (Same : Set (Fin N)) := by
      intro z₁ hz₁ z₂ hz₂ hdiv
      have hm1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hz₁)).2
      have hm2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hz₂)).2
      apply Fin.ext
      have h1 := Nat.div_add_mod z₁.val w
      have h2 := Nat.div_add_mod z₂.val w
      dsimp only at hdiv
      rw [hdiv, hm1, ← hm2] at h1
      exact h1.symm.trans h2
    have himg_sub : Same.image (fun z : Fin N => z.val / w) ⊆ Finset.range ((d - 1) / w + 1) := by
      intro k hk
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk
      have hzd : z.val < d := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
      have hle : z.val / w ≤ (d - 1) / w := Nat.div_le_div_right (by omega)
      exact Finset.mem_range.mpr (by omega)
    have hSame_le : Same.card ≤ (d - 1) / w + 1 := by
      calc Same.card = (Same.image (fun z : Fin N => z.val / w)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range ((d - 1) / w + 1)).card := Finset.card_le_card himg_sub
        _ = (d - 1) / w + 1 := Finset.card_range _
    rw [hOther_eq, Finset.card_erase_of_mem hdstar_mem]
    exact Nat.sub_le_of_le_add hSame_le
  · -- Case `w > d`: `val % w` is injective on `dpSet N d`, so `Other = ∅`.
    have hEmpty : Other = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      have hne : z ≠ dstar := (Finset.mem_erase.mp (Finset.mem_filter.mp hz).1).1
      have hzd : z.val < d := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hz).1).2).2
      have hdd : dstar.val < d := (Finset.mem_filter.mp hdstar).2
      have hmod := (Finset.mem_filter.mp hz).2
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      exact hne (Fin.ext hmod)
    rw [hEmpty, Finset.card_empty]
    exact Nat.zero_le _

/-- Boundary exit symmetry on `R' → U` (`R' ⊆ U`, `E = U \ R'`):
for any fixed `x ∈ R'` and any target subset `T ⊆ E`, the number of maps `q' : ↥R' → ↥U`
whose walk from `x` first exits `R'` into `T` is at most `(|T| / |E|) * |U|^|R'|`. -/
private lemma card_exit_into_subset_le {N : ℕ} {R' U T : Finset (Fin N)}
    (_hRU : R' ⊆ U) (hT : T ⊆ U \ R') (hE_pos : 0 < (U \ R').card) (x : Fin N) (_hx : x ∈ R') :
    let exitsAt (q' : ↥R' → ↥U) (e : Fin N) : Prop :=
      ∃ t : ℕ, 1 ≤ t ∧ (∀ i < t, (extMap (fun z : ↥R' => (q' z).1))^[i] x ∈ R') ∧
        (extMap (fun z : ↥R' => (q' z).1))^[t] x = e
    ((Finset.univ.filter (fun q' : ↥R' → ↥U => ∃ e ∈ T, exitsAt q' e)).card : ℝ) ≤
      ((T.card : ℝ) / ((U \ R').card : ℝ)) * ((U.card : ℝ) ^ R'.card) := by
  intro exitsAt
  let E := U \ R'
  -- Step 1: Any two boundary points `e₁, e₂ ∈ E` have the EXACT SAME exit count via `Equiv.swap`.
  have hcount_eq : ∀ e₁ ∈ E, ∀ e₂ ∈ E,
      (Finset.univ.filter (fun q' : ↥R' → ↥U => exitsAt q' e₁)).card =
      (Finset.univ.filter (fun q' : ↥R' → ↥U => exitsAt q' e₂)).card := by
    intro e₁ he₁ e₂ he₂
    have he₁U : e₁ ∈ U := (Finset.mem_sdiff.mp he₁).1
    have he₂U : e₂ ∈ U := (Finset.mem_sdiff.mp he₂).1
    have he₁R : e₁ ∉ R' := (Finset.mem_sdiff.mp he₁).2
    have he₂R : e₂ ∉ R' := (Finset.mem_sdiff.mp he₂).2
    let σ : ↥U ≃ ↥U := Equiv.swap ⟨e₁, he₁U⟩ ⟨e₂, he₂U⟩
    have hσ_fix : ∀ z : ↥U, z.1 ∈ R' → (σ z).1 = z.1 := by
      intro z hzR
      have hne1 : z ≠ ⟨e₁, he₁U⟩ := fun h => he₁R (by have h1 : z.1 = e₁ := congrArg Subtype.val h; exact h1 ▸ hzR)
      have hne2 : z ≠ ⟨e₂, he₂U⟩ := fun h => he₂R (by have h2 : z.1 = e₂ := congrArg Subtype.val h; exact h2 ▸ hzR)
      simp [σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    have hsim : ∀ (q' : ↥R' → ↥U) (t : ℕ)
        (hstay : ∀ i < t, (extMap (fun z : ↥R' => (q' z).1))^[i] x ∈ R'),
        (∀ i < t, (extMap (fun z : ↥R' => (σ (q' z)).1))^[i] x = (extMap (fun z : ↥R' => (q' z).1))^[i] x) ∧
        (∀ ht1 : 1 ≤ t, (extMap (fun z : ↥R' => (σ (q' z)).1))^[t] x =
          (σ (q' ⟨(extMap (fun z : ↥R' => (q' z).1))^[t - 1] x, hstay (t - 1) (by omega)⟩)).1) := by
      intro q' t hstay
      have hprefix : ∀ i < t, (extMap (fun z : ↥R' => (σ (q' z)).1))^[i] x =
          (extMap (fun z : ↥R' => (q' z).1))^[i] x := by
        intro i
        induction i with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          have hprev := ih (by omega)
          have hprevR : (extMap (fun z : ↥R' => (q' z).1))^[k] x ∈ R' := hstay k (by omega)
          have hnextR : (extMap (fun z : ↥R' => (q' z).1))^[k + 1] x ∈ R' := hstay (k + 1) hk
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hprev]
          simp only [extMap, hprevR, ↓reduceDIte]
          have hqR : (q' ⟨(extMap (fun z : ↥R' => (q' z).1))^[k] x, hprevR⟩).1 ∈ R' := by
            simpa [Function.iterate_succ_apply', extMap, hprevR] using hnextR
          exact hσ_fix _ hqR
      refine ⟨hprefix, fun ht1 => ?_⟩
      have hprev := hprefix (t - 1) (by omega)
      have hprevR : (extMap (fun z : ↥R' => (q' z).1))^[t - 1] x ∈ R' := hstay (t - 1) (by omega)
      conv_lhs => rw [show t = (t - 1) + 1 by omega, Function.iterate_succ_apply', hprev]
      simp only [extMap, hprevR, ↓reduceDIte]
    have hexit_iff : ∀ q' : ↥R' → ↥U, exitsAt q' e₁ ↔ exitsAt (σ ∘ q') e₂ := by
      intro q'
      constructor
      · rintro ⟨t, ht1, hstay, hend⟩
        obtain ⟨hpref, hlast⟩ := hsim q' t hstay
        refine ⟨t, ht1, fun i hi => by
            simp only [Function.comp_apply]; rw [hpref i hi]; exact hstay i hi, ?_⟩
        simp only [Function.comp_apply]
        rw [hlast ht1]
        have hq_eq : q' ⟨(extMap (fun z : ↥R' => (q' z).1))^[t - 1] x, hstay (t - 1) (by omega)⟩ = ⟨e₁, he₁U⟩ := by
          apply Subtype.ext
          have hstep : (extMap (fun z : ↥R' => (q' z).1))^[t] x =
              (q' ⟨(extMap (fun z : ↥R' => (q' z).1))^[t - 1] x, hstay (t - 1) (by omega)⟩).1 := by
            conv_lhs => rw [show t = (t - 1) + 1 by omega, Function.iterate_succ_apply']
            simp only [extMap, hstay (t - 1) (by omega), ↓reduceDIte]
          exact hstep.symm.trans hend
        rw [hq_eq]; simp [σ]
      · rintro ⟨t, ht1, hstay, hend⟩
        have hcomp : ∀ z : ↥R', σ ((σ ∘ q') z) = q' z := fun z => by simp [σ]
        obtain ⟨hpref, hlast⟩ := hsim (σ ∘ q') t hstay
        simp_rw [hcomp] at hpref hlast
        refine ⟨t, ht1, fun i hi => by rw [hpref i hi]; exact hstay i hi, ?_⟩
        rw [hlast ht1]
        have hq_eq : (σ ∘ q') ⟨(extMap (fun z : ↥R' => ((σ ∘ q') z).1))^[t - 1] x, hstay (t - 1) (by omega)⟩ =
            ⟨e₂, he₂U⟩ := by
          apply Subtype.ext
          have hstep : (extMap (fun z : ↥R' => ((σ ∘ q') z).1))^[t] x =
              ((σ ∘ q') ⟨(extMap (fun z : ↥R' => ((σ ∘ q') z).1))^[t - 1] x, hstay (t - 1) (by omega)⟩).1 := by
            conv_lhs => rw [show t = (t - 1) + 1 by omega, Function.iterate_succ_apply']
            simp only [extMap, hstay (t - 1) (by omega), ↓reduceDIte]
          exact hstep.symm.trans hend
        have hq_eq' : q' ⟨(extMap (fun z : ↥R' => ((σ ∘ q') z).1))^[t - 1] x, hstay (t - 1) (by omega)⟩ =
            ⟨e₁, he₁U⟩ := by
          have := congrArg σ hq_eq
          simpa [σ] using this
        exact congrArg Subtype.val hq_eq'
    let ebij : {q' : ↥R' → ↥U // q' ∈ Finset.univ.filter (fun q' => exitsAt q' e₁)} ≃
        {q' : ↥R' → ↥U // q' ∈ Finset.univ.filter (fun q' => exitsAt q' e₂)} :=
      { toFun := fun ⟨q', hq⟩ => ⟨σ ∘ q', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hexit_iff q').mp (Finset.mem_filter.mp hq).2⟩⟩
        invFun := fun ⟨q', hq⟩ => ⟨σ ∘ q', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hexit_iff (σ ∘ q')).mpr (by
            have hcomp : σ ∘ (σ ∘ q') = q' := by funext z; simp [σ]
            rw [hcomp]; exact (Finset.mem_filter.mp hq).2)⟩⟩
        left_inv := fun ⟨q', _⟩ => by apply Subtype.ext; funext z; simp [σ]
        right_inv := fun ⟨q', _⟩ => by apply Subtype.ext; funext z; simp [σ] }
    simpa only [Fintype.card_coe] using Fintype.card_congr ebij
  -- Step 2: Pairwise disjointness of `{q' | exitsAt q' e}` across `e ∈ E`.
  have hdisj : Set.PairwiseDisjoint (E : Set (Fin N))
      (fun e => Finset.univ.filter (fun q' : ↥R' → ↥U => exitsAt q' e)) := by
    intro e₁ he₁ e₂ he₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro q' h1 h2
    obtain ⟨t₁, _, hstay₁, hend₁⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨t₂, _, hstay₂, hend₂⟩ := (Finset.mem_filter.mp h2).2
    have he₁R : e₁ ∉ R' := (Finset.mem_sdiff.mp (Finset.mem_coe.mp he₁)).2
    have he₂R : e₂ ∉ R' := (Finset.mem_sdiff.mp (Finset.mem_coe.mp he₂)).2
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact he₁R (hend₁ ▸ hstay₂ t₁ hlt)
    · exact hne (hend₁.symm.trans hend₂)
    · exact he₂R (hend₂ ▸ hstay₁ t₂ hgt)
  -- Step 3: Pick any `e₀ ∈ E`, so each `e ∈ E` has count `c ≤ |U|^|R'| / |E|`.
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hE_pos
  set c := (Finset.univ.filter (fun q' : ↥R' → ↥U => exitsAt q' e₀)).card
  have hEc_le : E.card * c ≤ U.card ^ R'.card := by
    have hbi := Finset.card_biUnion hdisj
    have hsub : E.biUnion (fun e => Finset.univ.filter (fun q' : ↥R' → ↥U => exitsAt q' e)) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hle := Finset.card_le_card hsub
    rw [hbi, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe] at hle
    have hsum_c : ∑ e ∈ E, (Finset.univ.filter (fun q' : ↥R' → ↥U => exitsAt q' e)).card = E.card * c := by
      rw [Finset.sum_congr rfl fun e he => hcount_eq e he e₀ he₀, Finset.sum_const, smul_eq_mul]
    linarith
  have hT_eq : (Finset.univ.filter (fun q' : ↥R' → ↥U => ∃ e ∈ T, exitsAt q' e)).card = T.card * c := by
    have hbi_eq : Finset.univ.filter (fun q' : ↥R' → ↥U => ∃ e ∈ T, exitsAt q' e) =
        T.biUnion (fun e => Finset.univ.filter (fun q' : ↥R' → ↥U => exitsAt q' e)) := by
      ext q'; simp
    rw [hbi_eq, Finset.card_biUnion (hdisj.subset (Finset.coe_subset.mpr hT)),
      Finset.sum_congr rfl fun e he => hcount_eq e (hT he) e₀ he₀, Finset.sum_const, smul_eq_mul]
  rw [hT_eq, Nat.cast_mul]
  have hE_pos_r : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hE_pos
  have hEc_r : (E.card : ℝ) * (c : ℝ) ≤ (U.card : ℝ) ^ R'.card := by exact_mod_cast hEc_le
  have hc_le : (c : ℝ) ≤ (U.card : ℝ) ^ R'.card / (E.card : ℝ) := (le_div_iff₀' hE_pos_r).mpr hEc_r
  calc (T.card : ℝ) * (c : ℝ) ≤ (T.card : ℝ) * ((U.card : ℝ) ^ R'.card / (E.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hc_le (Nat.cast_nonneg _)
    _ = ((T.card : ℝ) / (E.card : ℝ)) * (U.card : ℝ) ^ R'.card := by ring

/-- Topological slot-reachability superset for `(q, y, hD)` on a fixed good downstream path. -/
private def nonDPReach {N : ℕ} {S₁ S₂ R U : Finset (Fin N)}
    (q : ↥R → ↥U) (P DStar : Finset (Fin N)) (x : Fin N) : Prop :=
  x ∈ S₁ ∪ S₂ ∪ P ∨
    (x ∈ R \ P ∧ ∃ t : ℕ, 1 ≤ t ∧
      (∀ i < t, (extMap (fun z : ↥R => (q z).1))^[i] x ∈ R \ P) ∧
      (extMap (fun z : ↥R => (q z).1))^[t] x ∈ P ∪ DStar)

private def slotReachSet {N d w : ℕ} {S₁ S₂ : Finset (Fin N)}
    (q : ↥(nonDPSet N d \ (S₁ ∪ S₂)) → ↥(Finset.univ \ (S₁ ∪ S₂)))
    (P : Finset (Fin N)) (dstar : Fin N) (hD : ↥(dpSet N d) → Fin N) : Finset (Fin N) :=
  let DStar := (dpSet N d).filter (fun z : Fin N => z.val % w = dstar.val % w)
  Finset.univ.filter (fun x : Fin N =>
    nonDPReach (S₁ := S₁) (S₂ := S₂) q P DStar x ∨
    ∃ hxD : x ∈ dpSet N d,
      hD ⟨x, hxD⟩ ∈ DStar ∨ nonDPReach (S₁ := S₁) (S₂ := S₂) q P DStar (hD ⟨x, hxD⟩))

set_option maxHeartbeats 800000 in
/-- Fixed-path Markov halving lemma: for any fixed disjoint `S₁, S₂ ⊆ nonDPSet N d` with
`|S₁| + |S₂| ≤ N^2 / d^2 ≤ N / 8`, and any fixed minimal downstream path `(P, qP, d*)` with
`P ⊆ R`, `|P| ≤ (2 * N) / d`, `d* ∈ D`, at least half of all extensions `(q' : (R \ P) → U, hD : D → Fin N)`
have `|slotReachSet| ≤ 2 * (N / w + 10 * N^2 / d^2)`. -/
private lemma slotMass_fiber_markov_half {N d w : ℕ}
    (hw : 1 ≤ w) (hd_lo : 8 * N ≤ d ^ 2) (hd_hi : 4 * d ≤ N) (hN2 : 2 ≤ N)
    {S₁ S₂ : Finset (Fin N)} (hS₁ : S₁ ⊆ nonDPSet N d) (hS₂ : S₂ ⊆ nonDPSet N d)
    (_hdisj : Disjoint S₁ S₂) (hk_ub : ((S₁.card + S₂.card : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 / (d : ℝ) ^ 2)
    (P : Finset (Fin N)) (hPR : P ⊆ nonDPSet N d \ (S₁ ∪ S₂))
    (hP_len : P.card ≤ (2 * N) / d)
    (dstar : Fin N) (hdstar : dstar ∈ dpSet N d)
    (qP : ↥P → ↥(Finset.univ \ (S₁ ∪ S₂))) :
    let R := nonDPSet N d \ (S₁ ∪ S₂)
    let U := Finset.univ \ (S₁ ∪ S₂)
    let extQ (q' : ↥(R \ P) → ↥U) : ↥R → ↥U := fun z =>
      if hz : z.1 ∈ P then qP ⟨z.1, hz⟩
      else q' ⟨z.1, Finset.mem_sdiff.mpr ⟨z.2, hz⟩⟩
    let GoodExt := Finset.univ.filter (fun p : (↥(R \ P) → ↥U) × (↥(dpSet N d) → Fin N) =>
      ((slotReachSet (N := N) (d := d) (w := w) (S₁ := S₁) (S₂ := S₂) (extQ p.1) P dstar p.2).card : ℝ) ≤
        2 * ((N : ℝ) / (w : ℝ) + 10 * (N : ℝ) ^ 2 / (d : ℝ) ^ 2))
    (1 / 2 : ℝ) * (((U.card : ℝ) ^ (R \ P).card) * (N : ℝ) ^ d) ≤ (GoodExt.card : ℝ) := by
  intro R U extQ GoodExt
  have hd1 : 1 ≤ d := by nlinarith
  have hdN : d ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  have hwpos : (0 : ℝ) < (w : ℝ) := by positivity
  let D := dpSet N d
  have hDcard : D.card = d := card_dpSet hdN
  let DStar := D.filter (fun z : Fin N => z.val % w = dstar.val % w)
  let R' := R \ P
  have hRU : R ⊆ U := fun z hz => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hz).2⟩
  have hR'U : R' ⊆ U := Finset.sdiff_subset.trans hRU
  have hDsubU : D ⊆ U := by
    intro z hz
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hzS => ?_⟩
    have hzd : z.val < d := (Finset.mem_filter.mp hz).2
    have hzndp : z ∈ nonDPSet N d := by
      rcases Finset.mem_union.mp hzS with h1 | h2
      · exact hS₁ h1
      · exact hS₂ h2
    have := (Finset.mem_filter.mp hzndp).2; omega
  have hPsubU : P ⊆ U := hPR.trans hRU
  have hE_eq : U \ R' = P ∪ D := by
    ext z
    simp only [R', R, U, D, nonDPSet, dpSet, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hznotS, hznotR'⟩
      by_cases hzd : z.val < d
      · exact Or.inr hzd
      · left
        by_contra hznP
        exact hznotR' ⟨⟨Nat.not_lt.mp hzd, hznotS⟩, hznP⟩
    · rintro (hzP | hzd)
      · exact ⟨fun h => (Finset.mem_sdiff.mp (hPR hzP)).2 (Finset.mem_union.mpr h), fun h => h.2 hzP⟩
      · refine ⟨fun h => (Finset.mem_sdiff.mp (hDsubU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzd⟩))).2
          (Finset.mem_union.mpr h), ?_⟩
        rintro ⟨⟨hge, _⟩, _⟩; omega
  have hdisj_PD : Disjoint P D := by
    rw [Finset.disjoint_left]; intro z hzP hzD
    have h1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hPR hzP)).1).2
    have h2 := (Finset.mem_filter.mp hzD).2; omega
  have hE_card : (U \ R').card = P.card + d := by
    rw [hE_eq, Finset.card_union_of_disjoint hdisj_PD, hDcard]
  have hE_pos : 0 < (U \ R').card := by rw [hE_card]; omega
  have hPDStar_sub : P ∪ DStar ⊆ U \ R' := by
    rw [hE_eq]; exact Finset.union_subset_union_right (Finset.filter_subset _ _)
  -- Step 1: On `R'`, `extMap (extQ q')` agrees with `extMap q'` until exiting `R'`.
  have hreach_eq : ∀ (q' : ↥R' → ↥U) (x : Fin N), x ∈ R' →
      (nonDPReach (S₁ := S₁) (S₂ := S₂) (extQ q') P DStar x ↔
        ∃ t : ℕ, 1 ≤ t ∧ (∀ i < t, (extMap (fun z : ↥R' => (q' z).1))^[i] x ∈ R') ∧
          (extMap (fun z : ↥R' => (q' z).1))^[t] x ∈ P ∪ DStar) := by
    intro q' x hxR'
    have hx_not_top : x ∉ S₁ ∪ S₂ ∪ P := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h12 | hP
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxR').1).2 h12
      · exact (Finset.mem_sdiff.mp hxR').2 hP
    have hsim_eq : ∀ (t : ℕ),
        (∀ i < t, (extMap (fun z : ↥R => (extQ q' z).1))^[i] x ∈ R') →
        ∀ i ≤ t, (extMap (fun z : ↥R => (extQ q' z).1))^[i] x =
          (extMap (fun z : ↥R' => (q' z).1))^[i] x := by
      intro t hstay i
      induction i with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hprevR' : (extMap (fun z : ↥R => (extQ q' z).1))^[k] x ∈ R' := hstay k (by omega)
        have hprevR : (extMap (fun z : ↥R => (extQ q' z).1))^[k] x ∈ R := (Finset.mem_sdiff.mp hprevR').1
        have hprevNotP : (extMap (fun z : ↥R => (extQ q' z).1))^[k] x ∉ P := (Finset.mem_sdiff.mp hprevR').2
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← hprev]
        simp only [extMap, hprevR, hprevR', ↓reduceDIte, extQ, hprevNotP]
    unfold nonDPReach
    have hxRP : x ∈ R \ P := hxR'
    simp only [hx_not_top, false_or, hxRP, true_and]
    constructor
    · rintro ⟨t, ht1, hstay, hend⟩
      have heq := hsim_eq t hstay
      exact ⟨t, ht1, fun i hi => by rw [← heq i (by omega)]; exact hstay i hi, by rw [← heq t le_rfl]; exact hend⟩
    · rintro ⟨t, ht1, hstay, hend⟩
      have hstay2 : ∀ i < t, (extMap (fun z : ↥R => (extQ q' z).1))^[i] x ∈ R' := by
        intro i hi
        induction i using Nat.strong_induction_on with
        | _ k ihk =>
          cases k with
          | zero => exact hxR'
          | succ j =>
            have hprev_stay : ∀ l < j + 1, (extMap (fun z : ↥R => (extQ q' z).1))^[l] x ∈ R' :=
              fun l hl => ihk l (by omega) (by omega)
            have heq := hsim_eq (j + 1) hprev_stay (j + 1) le_rfl
            rw [heq]; exact hstay (j + 1) hi
      have heq := hsim_eq t hstay2 t le_rfl
      exact ⟨t, ht1, hstay2, by rw [heq]; exact hend⟩
  -- Step 2: Average cardinality of `NonDPReachSet q'` over `q' : ↥R' → ↥U`.
  let NonDPSet (q' : ↥R' → ↥U) : Finset (Fin N) :=
    Finset.univ.filter (fun x : Fin N => nonDPReach (S₁ := S₁) (S₂ := S₂) (extQ q') P DStar x)
  have hDStar_card : (DStar.card : ℝ) ≤ 1 + ((d - 1 : ℕ) : ℝ) / (w : ℝ) := by
    let Other := (D.erase dstar).filter (fun z : Fin N => z.val % w = dstar.val % w)
    have hDStar_eq : DStar = insert dstar Other := by
      ext z; simp only [DStar, Other, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hzD, hmod⟩
        by_cases hzd : z = dstar
        · exact Or.inl hzd
        · exact Or.inr ⟨⟨hzd, hzD⟩, hmod⟩
      · rintro (rfl | ⟨⟨_, hzD⟩, hmod⟩)
        · exact ⟨hdstar, rfl⟩
        · exact ⟨hzD, hmod⟩
    have hnot : dstar ∉ Other := by simp [Other]
    rw [hDStar_eq, Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
    have hOther_le : Other.card ≤ (d - 1) / w := card_other_dp_in_slot_le hd1 hdN hw dstar hdstar
    have hOther_r : (Other.card : ℝ) ≤ ((d - 1 : ℕ) : ℝ) / (w : ℝ) := by
      have h1 : (Other.card : ℝ) * (w : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
        have : Other.card * w ≤ d - 1 := le_trans (Nat.mul_le_mul_right w hOther_le) (Nat.div_mul_le_self (d - 1) w)
        exact_mod_cast this
      exact (le_div_iff₀ hwpos).mpr h1
    linarith
  set m : ℝ := ((d - 1 : ℕ) : ℝ) / (w : ℝ)
  have hm_nn : 0 ≤ m := by positivity
  have hP_r : (P.card : ℝ) ≤ 2 * (N : ℝ) / (d : ℝ) := by
    have : P.card * d ≤ 2 * N := le_trans (Nat.mul_le_mul_right d hP_len) (Nat.div_mul_le_self (2 * N) d)
    have h1 : (P.card : ℝ) * (d : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast this
    exact (le_div_iff₀ hdpos).mpr h1
  have hR'_le : (R'.card : ℝ) ≤ (N : ℝ) - (d : ℝ) := by
    have h1 : R'.card ≤ (nonDPSet N d).card :=
      Finset.card_le_card (Finset.sdiff_subset.trans Finset.sdiff_subset)
    rw [card_nonDPSet hdN] at h1
    have h2 : (R'.card : ℝ) ≤ ((N - d : ℕ) : ℝ) := by exact_mod_cast h1
    rwa [Nat.cast_sub hdN] at h2
  have havg_nonDP :
      (∑ q' : ↥R' → ↥U, ((NonDPSet q').card : ℝ)) / ((U.card : ℝ) ^ R'.card) ≤
      (N : ℝ) ^ 2 / (d : ℝ) ^ 2 + (P.card : ℝ) +
        ((N : ℝ) - (d : ℝ)) * (((P.card : ℝ) + 1 + m) / (d : ℝ)) := by
    have hUpos : (0 : ℝ) < (U.card : ℝ) ^ R'.card := by
      have hU_ge : 1 ≤ U.card := by
        have := Finset.card_le_card hDsubU; rw [hDcard] at this; omega
      positivity
    -- Split `NonDPSet q'` into `(S₁ ∪ S₂ ∪ P)` and `R'`.
    have hpart_x : ∀ q' : ↥R' → ↥U,
        ((NonDPSet q').card : ℝ) =
        (((S₁ ∪ S₂ ∪ P).card : ℕ) : ℝ) +
        ((R'.filter (fun x => ∃ t : ℕ, 1 ≤ t ∧
          (∀ i < t, (extMap (fun z : ↥R' => (q' z).1))^[i] x ∈ R') ∧
          (extMap (fun z : ↥R' => (q' z).1))^[t] x ∈ P ∪ DStar)).card : ℝ) := by
      intro q'
      have hEq : NonDPSet q' = (S₁ ∪ S₂ ∪ P) ∪
          (R'.filter (fun x => ∃ t : ℕ, 1 ≤ t ∧
            (∀ i < t, (extMap (fun z : ↥R' => (q' z).1))^[i] x ∈ R') ∧
            (extMap (fun z : ↥R' => (q' z).1))^[t] x ∈ P ∪ DStar)) := by
        ext x
        simp only [NonDPSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Finset.mem_union, Finset.mem_filter]
        by_cases hxR' : x ∈ R'
        · rw [hreach_eq q' x hxR']
          have hnot : x ∉ S₁ ∪ S₂ ∪ P := by
            intro hmem; rcases Finset.mem_union.mp hmem with h12 | hP
            · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxR').1).2 h12
            · exact (Finset.mem_sdiff.mp hxR').2 hP
          simp only [hnot, hxR', false_or, true_and]
        · unfold nonDPReach
          have hnotRP : x ∉ R \ P := hxR'
          simp only [hxR', hnotRP, false_and, or_false]
      have hdisj' : Disjoint (S₁ ∪ S₂ ∪ P)
          (R'.filter (fun x => ∃ t : ℕ, 1 ≤ t ∧
            (∀ i < t, (extMap (fun z : ↥R' => (q' z).1))^[i] x ∈ R') ∧
            (extMap (fun z : ↥R' => (q' z).1))^[t] x ∈ P ∪ DStar)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have hxR' := (Finset.mem_filter.mp h2).1
        rcases Finset.mem_union.mp h1 with h12 | hP
        · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxR').1).2 h12
        · exact (Finset.mem_sdiff.mp hxR').2 hP
      rw [hEq, Finset.card_union_of_disjoint hdisj', Nat.cast_add]
    simp_rw [hpart_x]
    rw [Finset.sum_add_distrib, add_div, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow,
      mul_div_cancel_left₀ _ hUpos.ne']
    have htop_le : ((S₁ ∪ S₂ ∪ P).card : ℝ) ≤ (N : ℝ) ^ 2 / (d : ℝ) ^ 2 + (P.card : ℝ) := by
      have h1 : (S₁ ∪ S₂ ∪ P).card ≤ S₁.card + S₂.card + P.card :=
        le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      have h2 : ((S₁ ∪ S₂ ∪ P).card : ℝ) ≤ ((S₁.card + S₂.card : ℕ) : ℝ) + (P.card : ℝ) := by
        exact_mod_cast h1
      linarith
    have hR'_sum :
        (∑ q' : ↥R' → ↥U, ((R'.filter (fun x => ∃ t : ℕ, 1 ≤ t ∧
          (∀ i < t, (extMap (fun z : ↥R' => (q' z).1))^[i] x ∈ R') ∧
          (extMap (fun z : ↥R' => (q' z).1))^[t] x ∈ P ∪ DStar)).card : ℝ)) /
          ((U.card : ℝ) ^ R'.card) ≤
        ((N : ℝ) - (d : ℝ)) * (((P.card : ℝ) + 1 + m) / (d : ℝ)) := by
      have hswap :
          ∑ q' : ↥R' → ↥U, ((R'.filter (fun x => ∃ t : ℕ, 1 ≤ t ∧
            (∀ i < t, (extMap (fun z : ↥R' => (q' z).1))^[i] x ∈ R') ∧
            (extMap (fun z : ↥R' => (q' z).1))^[t] x ∈ P ∪ DStar)).card : ℝ) =
          ∑ x ∈ R', ((Finset.univ.filter (fun q' : ↥R' → ↥U => ∃ e ∈ P ∪ DStar,
            ∃ t : ℕ, 1 ≤ t ∧ (∀ i < t, (extMap (fun z : ↥R' => (q' z).1))^[i] x ∈ R') ∧
              (extMap (fun z : ↥R' => (q' z).1))^[t] x = e)).card : ℝ) := by
        simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun q' _ => ?_
        have hiff : (∃ t : ℕ, 1 ≤ t ∧
            (∀ i < t, (extMap (fun z : ↥R' => (q' z).1))^[i] x ∈ R') ∧
            (extMap (fun z : ↥R' => (q' z).1))^[t] x ∈ P ∪ DStar) ↔
            (∃ e ∈ P ∪ DStar, ∃ t : ℕ, 1 ≤ t ∧
              (∀ i < t, (extMap (fun z : ↥R' => (q' z).1))^[i] x ∈ R') ∧
              (extMap (fun z : ↥R' => (q' z).1))^[t] x = e) := by
          constructor
          · rintro ⟨t, ht1, hs, hm⟩; exact ⟨_, hm, t, ht1, hs, rfl⟩
          · rintro ⟨e, he, t, ht1, hs, rfl⟩; exact ⟨t, ht1, hs, he⟩
        by_cases h1 : ∃ t : ℕ, 1 ≤ t ∧
            (∀ i < t, (extMap (fun z : ↥R' => (q' z).1))^[i] x ∈ R') ∧
            (extMap (fun z : ↥R' => (q' z).1))^[t] x ∈ P ∪ DStar
        · simp only [h1, hiff.mp h1, ↓reduceIte]
        · have h2 : ¬ (∃ e ∈ P ∪ DStar, ∃ t : ℕ, 1 ≤ t ∧
              (∀ i < t, (extMap (fun z : ↥R' => (q' z).1))^[i] x ∈ R') ∧
              (extMap (fun z : ↥R' => (q' z).1))^[t] x = e) := fun h => h1 (hiff.mpr h)
          simp only [h1, h2, ↓reduceIte]
      rw [hswap, Finset.sum_div]
      have hper_x : ∀ x ∈ R',
          ((Finset.univ.filter (fun q' : ↥R' → ↥U => ∃ e ∈ P ∪ DStar,
            ∃ t : ℕ, 1 ≤ t ∧ (∀ i < t, (extMap (fun z : ↥R' => (q' z).1))^[i] x ∈ R') ∧
              (extMap (fun z : ↥R' => (q' z).1))^[t] x = e)).card : ℝ) / ((U.card : ℝ) ^ R'.card) ≤
          ((P.card : ℝ) + 1 + m) / (d : ℝ) := by
        intro x hx
        have hsym := card_exit_into_subset_le hR'U hPDStar_sub hE_pos x hx
        dsimp only at hsym
        have h1 := (div_le_iff₀ hUpos).mpr hsym
        refine le_trans h1 ?_
        have hnum : ((P ∪ DStar).card : ℝ) ≤ (P.card : ℝ) + 1 + m := by
          have hc : ((P ∪ DStar).card : ℝ) ≤ (P.card : ℝ) + (DStar.card : ℝ) := by
            exact_mod_cast Finset.card_union_le P DStar
          linarith
        have hden : (d : ℝ) ≤ ((U \ R').card : ℝ) := by rw [hE_card, Nat.cast_add]; linarith
        exact le_trans (div_le_div_of_nonneg_right hnum (by positivity))
          (div_le_div_of_nonneg_left (by positivity) hdpos hden)
      calc ∑ x ∈ R', _ ≤ ∑ _x ∈ R', (((P.card : ℝ) + 1 + m) / (d : ℝ)) := Finset.sum_le_sum hper_x
        _ = (R'.card : ℝ) * (((P.card : ℝ) + 1 + m) / (d : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((N : ℝ) - (d : ℝ)) * (((P.card : ℝ) + 1 + m) / (d : ℝ)) := by gcongr
    linarith
  -- Step 3: Average cardinality of `slotReachSet` over `(q', hD)`.
  have havg_slot :
      (∑ p : (↥R' → ↥U) × (↥D → Fin N),
        ((slotReachSet (N := N) (d := d) (w := w) (S₁ := S₁) (S₂ := S₂) (extQ p.1) P dstar p.2).card : ℝ)) /
        (((U.card : ℝ) ^ R'.card) * (N : ℝ) ^ d) ≤
      (N : ℝ) / (w : ℝ) + 10 * (N : ℝ) ^ 2 / (d : ℝ) ^ 2 := by
    have hUpos : (0 : ℝ) < (U.card : ℝ) ^ R'.card := by
      have hU_ge : 1 ≤ U.card := by
        have := Finset.card_le_card hDsubU; rw [hDcard] at this; omega
      positivity
    have hNd_pos : (0 : ℝ) < (N : ℝ) ^ d := by positivity
    -- For fixed `q'`, average over `hD : ↥D → Fin N`:
    have hper_q' : ∀ q' : ↥R' → ↥U,
        (∑ hD : ↥D → Fin N,
          ((slotReachSet (N := N) (d := d) (w := w) (S₁ := S₁) (S₂ := S₂) (extQ q') P dstar hD).card : ℝ)) ≤
        (N : ℝ) ^ d * (((NonDPSet q').card : ℝ) +
          ((d : ℝ) / (N : ℝ)) * ((DStar.card : ℝ) + ((NonDPSet q').card : ℝ))) := by
      intro q'
      let Target : Finset (Fin N) := DStar ∪ NonDPSet q'
      have hT_le : (Target.card : ℝ) ≤ (DStar.card : ℝ) + ((NonDPSet q').card : ℝ) := by
        exact_mod_cast Finset.card_union_le DStar (NonDPSet q')
      have hcard_split : ∀ hD : ↥D → Fin N,
          ((slotReachSet (N := N) (d := d) (w := w) (S₁ := S₁) (S₂ := S₂) (extQ q') P dstar hD).card : ℝ) ≤
          ((NonDPSet q').card : ℝ) +
            ((Finset.univ.filter (fun z : ↥D => hD z ∈ Target)).card : ℝ) := by
        intro hD
        have hsub : slotReachSet (N := N) (d := d) (w := w) (S₁ := S₁) (S₂ := S₂) (extQ q') P dstar hD ⊆
            NonDPSet q' ∪ (Finset.univ.filter (fun z : ↥D => hD z ∈ Target)).image Subtype.val := by
          intro x hx
          rcases (Finset.mem_filter.mp hx).2 with hndp | ⟨hxD, hhit⟩
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hndp⟩)
          · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨x, hxD⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
            rcases hhit with h1 | h2
            · exact Finset.mem_union_left _ h1
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
        have hle := le_trans (Finset.card_le_card hsub)
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_image_le _))
        exact_mod_cast hle
      have hsum_D : ∑ hD : ↥D → Fin N, ((Finset.univ.filter (fun z : ↥D => hD z ∈ Target)).card : ℝ) =
          (d : ℝ) * (Target.card : ℝ) * (N : ℝ) ^ (d - 1) := by
        simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        rw [Finset.sum_comm]
        have hper_z : ∀ z : ↥D,
            (∑ hD : ↥D → Fin N, if hD z ∈ Target then (1 : ℝ) else 0) =
            (Target.card : ℝ) * (N : ℝ) ^ (d - 1) := by
          intro z
          rw [Finset.sum_boole]
          let e : {hD : ↥D → Fin N // hD ∈ Finset.univ.filter (fun hD : ↥D → Fin N => hD z ∈ Target)} ≃
              ↥Target × (↥(Finset.univ.erase z) → Fin N) :=
            { toFun := fun ⟨hD, hh⟩ => (⟨hD z, (Finset.mem_filter.mp hh).2⟩, fun y => hD y.1)
              invFun := fun ⟨a, g⟩ =>
                ⟨fun y => if hyz : y = z then a.1
                  else g ⟨y, Finset.mem_erase.mpr ⟨hyz, Finset.mem_univ y⟩⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [a.2]⟩⟩
              left_inv := fun ⟨hD, _⟩ => by
                apply Subtype.ext; funext y; dsimp only
                by_cases hyz : y = z
                · subst hyz; simp
                · simp [hyz]
              right_inv := fun ⟨a, g⟩ => by
                refine Prod.ext (Subtype.ext (by simp)) (funext fun ⟨y, hy⟩ => ?_)
                have hyz : y ≠ z := (Finset.mem_erase.mp hy).1
                simp [hyz] }
          have hc := Fintype.card_congr e
          rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ z),
            Finset.card_univ, Fintype.card_coe, hDcard] at hc
          exact_mod_cast hc
        simp_rw [hper_z]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hDcard, nsmul_eq_mul]
        ring
      calc ∑ hD : ↥D → Fin N, ((slotReachSet (N := N) (d := d) (w := w) (S₁ := S₁) (S₂ := S₂) (extQ q') P dstar hD).card : ℝ)
          ≤ ∑ hD : ↥D → Fin N, (((NonDPSet q').card : ℝ) +
              ((Finset.univ.filter (fun z : ↥D => hD z ∈ Target)).card : ℝ)) :=
            Finset.sum_le_sum fun hD _ => hcard_split hD
        _ = (N : ℝ) ^ d * ((NonDPSet q').card : ℝ) +
              (d : ℝ) * (Target.card : ℝ) * (N : ℝ) ^ (d - 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
              Fintype.card_fin, Fintype.card_coe, hDcard, nsmul_eq_mul, Nat.cast_pow, hsum_D]
        _ ≤ (N : ℝ) ^ d * ((NonDPSet q').card : ℝ) +
              (d : ℝ) * ((DStar.card : ℝ) + ((NonDPSet q').card : ℝ)) * (N : ℝ) ^ (d - 1) := by
            gcongr
        _ = (N : ℝ) ^ d * (((NonDPSet q').card : ℝ) +
              ((d : ℝ) / (N : ℝ)) * ((DStar.card : ℝ) + ((NonDPSet q').card : ℝ))) := by
            have hpow : (N : ℝ) ^ d = (N : ℝ) * (N : ℝ) ^ (d - 1) := by
              conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
            rw [hpow]; field_simp [hNpos.ne']
    have hsum_all :
        (∑ p : (↥R' → ↥U) × (↥D → Fin N),
          ((slotReachSet (N := N) (d := d) (w := w) (S₁ := S₁) (S₂ := S₂) (extQ p.1) P dstar p.2).card : ℝ)) /
          (((U.card : ℝ) ^ R'.card) * (N : ℝ) ^ d) ≤
        (1 + (d : ℝ) / (N : ℝ)) * ((∑ q' : ↥R' → ↥U, ((NonDPSet q').card : ℝ)) / ((U.card : ℝ) ^ R'.card)) +
          ((d : ℝ) / (N : ℝ)) * (DStar.card : ℝ) := by
      rw [Fintype.sum_prod_type]
      have hle1 : ∑ q' : ↥R' → ↥U, ∑ hD : ↥D → Fin N,
            ((slotReachSet (N := N) (d := d) (w := w) (S₁ := S₁) (S₂ := S₂) (extQ q') P dstar hD).card : ℝ) ≤
          ∑ q' : ↥R' → ↥U, (N : ℝ) ^ d * (((NonDPSet q').card : ℝ) +
            ((d : ℝ) / (N : ℝ)) * ((DStar.card : ℝ) + ((NonDPSet q').card : ℝ))) :=
        Finset.sum_le_sum fun q' _ => hper_q' q'
      refine le_trans (div_le_div_of_nonneg_right hle1 (by positivity)) (le_of_eq ?_)
      rw [← Finset.mul_sum, mul_comm ((N : ℝ) ^ d), mul_div_mul_right _ _ hNd_pos.ne']
      have hrew : ∑ q' : ↥R' → ↥U, (((NonDPSet q').card : ℝ) +
            ((d : ℝ) / (N : ℝ)) * ((DStar.card : ℝ) + ((NonDPSet q').card : ℝ))) =
          (1 + (d : ℝ) / (N : ℝ)) * (∑ q' : ↥R' → ↥U, ((NonDPSet q').card : ℝ)) +
          ((U.card : ℝ) ^ R'.card) * (((d : ℝ) / (N : ℝ)) * (DStar.card : ℝ)) := by
        have hterm : ∀ q' : ↥R' → ↥U, (((NonDPSet q').card : ℝ) +
              ((d : ℝ) / (N : ℝ)) * ((DStar.card : ℝ) + ((NonDPSet q').card : ℝ))) =
            (1 + (d : ℝ) / (N : ℝ)) * ((NonDPSet q').card : ℝ) + ((d : ℝ) / (N : ℝ)) * (DStar.card : ℝ) :=
          fun _ => by ring
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow]
      rw [hrew, add_div, mul_div_assoc, mul_div_cancel_left₀ _ hUpos.ne']
    refine le_trans hsum_all ?_
    have h1 := mul_le_mul_of_nonneg_left havg_nonDP (show (0 : ℝ) ≤ 1 + (d : ℝ) / (N : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hDStar_card (show (0 : ℝ) ≤ (d : ℝ) / (N : ℝ) by positivity)
    refine le_trans (add_le_add h1 h2) ?_
    -- Exact algebraic cancellation of the `m = (d - 1) / w` terms to `m * (N / d) ≤ N / w`!
    have hm_part :
        (1 + (d : ℝ) / (N : ℝ)) * (((N : ℝ) - (d : ℝ)) * (m / (d : ℝ))) + ((d : ℝ) / (N : ℝ)) * m ≤
        (N : ℝ) / (w : ℝ) := by
      have hexact : (1 + (d : ℝ) / (N : ℝ)) * (((N : ℝ) - (d : ℝ)) * (m / (d : ℝ))) + ((d : ℝ) / (N : ℝ)) * m =
          (N : ℝ) / (d : ℝ) * m := by field_simp [hNpos.ne', hdpos.ne']; ring
      rw [hexact]
      have hm_le : m ≤ (d : ℝ) / (w : ℝ) := by
        dsimp only [m]
        have : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
        exact div_le_div_of_nonneg_right this hwpos.le
      calc (N : ℝ) / (d : ℝ) * m ≤ (N : ℝ) / (d : ℝ) * ((d : ℝ) / (w : ℝ)) :=
            mul_le_mul_of_nonneg_left hm_le (by positivity)
        _ = (N : ℝ) / (w : ℝ) := by field_simp [hdpos.ne', hwpos.ne']
    -- Bound the non-`m` part by `10 * N^2 / d^2` using `4 * d ≤ N`!
    have h4dN : 4 * (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hd_hi
    have hdn_le : (d : ℝ) / (N : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ hNpos]; linarith
    have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ 2 / (16 * (d : ℝ) ^ 2) := by
      rw [one_le_div (by positivity)]; nlinarith
    have hnd_le : (N : ℝ) / (d : ℝ) ≤ (N : ℝ) ^ 2 / (4 * (d : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ hdpos (by positivity)]
      have hmul : (N : ℝ) * (4 * (d : ℝ)) ≤ (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left h4dN hNpos.le
      have hmul2 : (N : ℝ) * (4 * (d : ℝ)) * (d : ℝ) ≤ (N : ℝ) * (N : ℝ) * (d : ℝ) :=
        mul_le_mul_of_nonneg_right hmul hdpos.le
      linarith [show (N : ℝ) * (4 * (d : ℝ) ^ 2) = (N : ℝ) * (4 * (d : ℝ)) * (d : ℝ) by ring,
        show (N : ℝ) ^ 2 * (d : ℝ) = (N : ℝ) * (N : ℝ) * (d : ℝ) by ring]
    have hsplit_alg :
        (1 + (d : ℝ) / (N : ℝ)) * ((N : ℝ) ^ 2 / (d : ℝ) ^ 2 + (P.card : ℝ) +
          ((N : ℝ) - (d : ℝ)) * (((P.card : ℝ) + 1 + m) / (d : ℝ))) + ((d : ℝ) / (N : ℝ)) * (1 + m) =
        ((1 + (d : ℝ) / (N : ℝ)) * (((N : ℝ) - (d : ℝ)) * (m / (d : ℝ))) + ((d : ℝ) / (N : ℝ)) * m) +
        (1 + (d : ℝ) / (N : ℝ)) * ((N : ℝ) ^ 2 / (d : ℝ) ^ 2 + (P.card : ℝ) +
          ((N : ℝ) - (d : ℝ)) * (((P.card : ℝ) + 1) / (d : ℝ))) + (d : ℝ) / (N : ℝ) := by ring
    rw [hsplit_alg]
    have hrest_le :
        (1 + (d : ℝ) / (N : ℝ)) * ((N : ℝ) ^ 2 / (d : ℝ) ^ 2 + (P.card : ℝ) +
          ((N : ℝ) - (d : ℝ)) * (((P.card : ℝ) + 1) / (d : ℝ))) + (d : ℝ) / (N : ℝ) ≤
        10 * (N : ℝ) ^ 2 / (d : ℝ) ^ 2 := by
      have hterm1 : (P.card : ℝ) + 1 ≤ 2 * (N : ℝ) / (d : ℝ) + 1 := by linarith
      have hNmd_le : (N : ℝ) - (d : ℝ) ≤ (N : ℝ) := by linarith
      have hterm2 : ((N : ℝ) - (d : ℝ)) * (((P.card : ℝ) + 1) / (d : ℝ)) ≤
          2 * (N : ℝ) ^ 2 / (d : ℝ) ^ 2 + (N : ℝ) / (d : ℝ) := by
        have h0 : 0 ≤ ((P.card : ℝ) + 1) / (d : ℝ) := by positivity
        have h1' : ((N : ℝ) - (d : ℝ)) * (((P.card : ℝ) + 1) / (d : ℝ)) ≤
            (N : ℝ) * (((P.card : ℝ) + 1) / (d : ℝ)) := mul_le_mul_of_nonneg_right hNmd_le h0
        have h2' : (N : ℝ) * (((P.card : ℝ) + 1) / (d : ℝ)) ≤
            (N : ℝ) * ((2 * (N : ℝ) / (d : ℝ) + 1) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hterm1 hdpos.le) hNpos.le
        have h3' : (N : ℝ) * ((2 * (N : ℝ) / (d : ℝ) + 1) / (d : ℝ)) =
            2 * (N : ℝ) ^ 2 / (d : ℝ) ^ 2 + (N : ℝ) / (d : ℝ) := by field_simp [hdpos.ne']
        linarith
      have h2sq : 2 * (N : ℝ) ^ 2 / (d : ℝ) ^ 2 = 2 * ((N : ℝ) ^ 2 / (d : ℝ) ^ 2) := by ring
      have h4sq : 4 * (N : ℝ) ^ 2 / (d : ℝ) ^ 2 = 4 * ((N : ℝ) ^ 2 / (d : ℝ) ^ 2) := by ring
      have h10sq : 10 * (N : ℝ) ^ 2 / (d : ℝ) ^ 2 = 10 * ((N : ℝ) ^ 2 / (d : ℝ) ^ 2) := by ring
      have hinner : (N : ℝ) ^ 2 / (d : ℝ) ^ 2 + (P.card : ℝ) +
          ((N : ℝ) - (d : ℝ)) * (((P.card : ℝ) + 1) / (d : ℝ)) ≤
          4 * (N : ℝ) ^ 2 / (d : ℝ) ^ 2 := by
        have hnn : 0 ≤ (N : ℝ) ^ 2 / (d : ℝ) ^ 2 := by positivity
        have h2nd : 2 * (N : ℝ) / (d : ℝ) = 2 * ((N : ℝ) / (d : ℝ)) := by ring
        have hq : (N : ℝ) ^ 2 / (4 * (d : ℝ) ^ 2) = (1 / 4 : ℝ) * ((N : ℝ) ^ 2 / (d : ℝ) ^ 2) := by ring
        linarith
      have hnn_in : 0 ≤ (N : ℝ) ^ 2 / (d : ℝ) ^ 2 + (P.card : ℝ) +
          ((N : ℝ) - (d : ℝ)) * (((P.card : ℝ) + 1) / (d : ℝ)) := by
        have hd_le_N : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdN
        have hNmd_nn : 0 ≤ (N : ℝ) - (d : ℝ) := by linarith
        positivity
      have hmul_le : (1 + (d : ℝ) / (N : ℝ)) * ((N : ℝ) ^ 2 / (d : ℝ) ^ 2 + (P.card : ℝ) +
          ((N : ℝ) - (d : ℝ)) * (((P.card : ℝ) + 1) / (d : ℝ))) ≤
          (5 / 4 : ℝ) * (4 * (N : ℝ) ^ 2 / (d : ℝ) ^ 2) :=
        mul_le_mul (by linarith) hinner hnn_in (by norm_num)
      have hnn : 0 ≤ (N : ℝ) ^ 2 / (d : ℝ) ^ 2 := by positivity
      have h16 : (N : ℝ) ^ 2 / (16 * (d : ℝ) ^ 2) = (1 / 16 : ℝ) * ((N : ℝ) ^ 2 / (d : ℝ) ^ 2) := by ring
      linarith
    linarith
  -- Step 4: Markov's inequality on `(↥R' → ↥U) × (↥D → Fin N)`.
  set B : ℝ := (N : ℝ) / (w : ℝ) + 10 * (N : ℝ) ^ 2 / (d : ℝ) ^ 2
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  let Bad := Finset.univ.filter (fun p : (↥R' → ↥U) × (↥D → Fin N) =>
    2 * B < ((slotReachSet (N := N) (d := d) (w := w) (S₁ := S₁) (S₂ := S₂) (extQ p.1) P dstar p.2).card : ℝ))
  have hBad_le : (Bad.card : ℝ) ≤ (1 / 2 : ℝ) * (((U.card : ℝ) ^ R'.card) * (N : ℝ) ^ d) := by
    have h1 : (2 * B) * (Bad.card : ℝ) ≤
        ∑ p ∈ Bad, ((slotReachSet (N := N) (d := d) (w := w) (S₁ := S₁) (S₂ := S₂) (extQ p.1) P dstar p.2).card : ℝ) := by
      calc (2 * B) * (Bad.card : ℝ) = ∑ _p ∈ Bad, (2 * B) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ p ∈ Bad, _ := Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2.le
    have h2 : ∑ p ∈ Bad, ((slotReachSet (N := N) (d := d) (w := w) (S₁ := S₁) (S₂ := S₂) (extQ p.1) P dstar p.2).card : ℝ) ≤
        ∑ p : (↥R' → ↥U) × (↥D → Fin N),
          ((slotReachSet (N := N) (d := d) (w := w) (S₁ := S₁) (S₂ := S₂) (extQ p.1) P dstar p.2).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Bad) (fun _ _ _ => Nat.cast_nonneg _)
    have hUpos : (0 : ℝ) < ((U.card : ℝ) ^ R'.card) * (N : ℝ) ^ d := by
      have hU_ge : 1 ≤ U.card := by
        have := Finset.card_le_card hDsubU; rw [hDcard] at this; omega
      positivity
    have h3 : ∑ p : (↥R' → ↥U) × (↥D → Fin N),
          ((slotReachSet (N := N) (d := d) (w := w) (S₁ := S₁) (S₂ := S₂) (extQ p.1) P dstar p.2).card : ℝ) ≤
        B * (((U.card : ℝ) ^ R'.card) * (N : ℝ) ^ d) :=
      (div_le_iff₀ hUpos).mp havg_slot
    have htot_le : B * (2 * (Bad.card : ℝ)) ≤ B * (((U.card : ℝ) ^ R'.card) * (N : ℝ) ^ d) := by
      have h123 : (2 * B) * (Bad.card : ℝ) ≤ B * (((U.card : ℝ) ^ R'.card) * (N : ℝ) ^ d) :=
        le_trans h1 (le_trans h2 h3)
      linarith
    have h2Bad : 2 * (Bad.card : ℝ) ≤ ((U.card : ℝ) ^ R'.card) * (N : ℝ) ^ d :=
      le_of_mul_le_mul_left htot_le hB_pos
    linarith
  have hpart : (Finset.univ : Finset ((↥R' → ↥U) × (↥D → Fin N))).card = GoodExt.card + Bad.card := by
    have hG_eq : GoodExt = Finset.univ.filter (fun p : (↥R' → ↥U) × (↥D → Fin N) =>
        ¬ (2 * B < ((slotReachSet (N := N) (d := d) (w := w) (S₁ := S₁) (S₂ := S₂) (extQ p.1) P dstar p.2).card : ℝ))) := by
      ext p; simp only [GoodExt, B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    rw [hG_eq, add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := Finset.univ) _).symm
  have htot_r : (((U.card : ℝ) ^ R'.card) * (N : ℝ) ^ d) = (GoodExt.card : ℝ) + (Bad.card : ℝ) := by
    have hcard_u : (Finset.univ : Finset ((↥R' → ↥U) × (↥D → Fin N))).card = U.card ^ R'.card * N ^ d := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, Fintype.card_fin, hDcard]
    rw [hcard_u] at hpart
    exact_mod_cast hpart
  linarith

/-! ### Part 5: Downstream-walk + slot-mass combined quarter-probability lemma -/

private lemma downstream_and_slot_good_quarter {N d w : ℕ}
    (hw : 1 ≤ w) (hd_lo : 8 * N ≤ d ^ 2) (hd_hi : 4 * d ≤ N) (hN2 : 2 ≤ N)
    {S₁ S₂ : Finset (Fin N)} (hS₁ : S₁ ⊆ nonDPSet N d) (hS₂ : S₂ ⊆ nonDPSet N d)
    (hdisj : Disjoint S₁ S₂)
    (hsmall : S₁.card + S₂.card ≤ N / 8)
    (hk_ub : ((S₁.card + S₂.card : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 / (d : ℝ) ^ 2) :
    let R := nonDPSet N d \ (S₁ ∪ S₂)
    let U := Finset.univ \ (S₁ ∪ S₂)
    let L_y := (2 * N) / d
    let GoodDownSlot := Finset.univ.filter (fun p : ((↥R → ↥U) × Fin N) × (↥(dpSet N d) → Fin N) =>
      p.1.2 ∈ U ∧
      ∃ s : ℕ, s ≤ L_y ∧
        (∀ i < s, ∃ _ : ((extMap (fun x : ↥R => (p.1.1 x).1))^[i] p.1.2) ∈ R,
          d ≤ ((extMap (fun x : ↥R => (p.1.1 x).1))^[i] p.1.2).val) ∧
        ((extMap (fun x : ↥R => (p.1.1 x).1))^[s] p.1.2).val < d ∧
        let P := (Finset.range s).image (fun i => (extMap (fun x : ↥R => (p.1.1 x).1))^[i] p.1.2)
        let dstar := (extMap (fun x : ↥R => (p.1.1 x).1))^[s] p.1.2
        ((slotReachSet (N := N) (d := d) (w := w) (S₁ := S₁) (S₂ := S₂) p.1.1 P dstar p.2).card : ℝ) ≤
          2 * ((N : ℝ) / (w : ℝ) + 10 * (N : ℝ) ^ 2 / (d : ℝ) ^ 2))
    (1 / 4 : ℝ) * (((U.card : ℝ) ^ R.card) * (N : ℝ) ^ (d + 1)) ≤ (GoodDownSlot.card : ℝ) := by
  intro R U L_y GoodDownSlot
  have hd1 : 1 ≤ d := by nlinarith
  have hdN : d ≤ N := by omega
  let GoodDown := Finset.univ.filter (fun p : (↥R → ↥U) × Fin N =>
    p.2 ∈ U ∧
    ∃ s : ℕ, s ≤ L_y ∧
      (∀ i < s, ∃ _ : ((extMap (fun x : ↥R => (p.1 x).1))^[i] p.2) ∈ R,
        d ≤ ((extMap (fun x : ↥R => (p.1 x).1))^[i] p.2).val) ∧
      ((extMap (fun x : ↥R => (p.1 x).1))^[s] p.2).val < d)
  have hdown := downstream_walk_good_prob hN2 hd_lo hd_hi hS₁ hS₂ hdisj hsmall
  dsimp only at hdown
  -- For each `p = (q, y) ∈ GoodDown`, extract its canonical path signature:
  -- `(P, qP_ext, y, dstar)` where `qP_ext : Fin N → Fin N` records `q` on `P` and `y` outside `P`
  -- (so the signature lives in a fixed non-dependent type!).
  let minS (p : (↥R → ↥U) × Fin N) (hp : p ∈ GoodDown) : ℕ :=
    Nat.find (Finset.mem_filter.mp hp).2.2
  have hminS_spec : ∀ p hp,
      minS p hp ≤ L_y ∧
      (∀ i < minS p hp, ∃ _ : ((extMap (fun x : ↥R => (p.1 x).1))^[i] p.2) ∈ R,
        d ≤ ((extMap (fun x : ↥R => (p.1 x).1))^[i] p.2).val) ∧
      ((extMap (fun x : ↥R => (p.1 x).1))^[minS p hp] p.2).val < d := fun p hp =>
    Nat.find_spec (Finset.mem_filter.mp hp).2.2
  let pathOf (p : (↥R → ↥U) × Fin N) (hp : p ∈ GoodDown) : Finset (Fin N) :=
    (Finset.range (minS p hp)).image (fun i => (extMap (fun x : ↥R => (p.1 x).1))^[i] p.2)
  let sigOf (p : (↥R → ↥U) × Fin N) : Finset (Fin N) × (Fin N → Fin N) × Fin N × Fin N :=
    if hp : p ∈ GoodDown then
      let P := pathOf p hp
      let s := minS p hp
      (P,
       fun z => if hz : z ∈ P then (p.1 ⟨z, by
         obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
         exact (hminS_spec p hp).2.1 i (Finset.mem_range.mp hi) |>.1⟩).1 else z,
       p.2,
       (extMap (fun x : ↥R => (p.1 x).1))^[s] p.2)
    else (∅, id, p.2, p.2)
  let Sigs := GoodDown.image sigOf
  -- On every fiber `F_sig := GoodDown.filter (fun p => sigOf p = sig)`, `F_sig ×ˢ univ` has at least half in `GoodDownSlot`!
  have hfiber_half : ∀ sig ∈ Sigs,
      (1 / 2 : ℝ) * (((GoodDown.filter (fun p => sigOf p = sig)).card : ℝ) * (N : ℝ) ^ d) ≤
      (((GoodDown.filter (fun p => sigOf p = sig)) ×ˢ (Finset.univ : Finset (↥(dpSet N d) → Fin N))).filter
        (fun ph => ph ∈ GoodDownSlot)).card := by
    intro sig hsig
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hsig
    let P := pathOf p₀ hp₀
    let s₀ := minS p₀ hp₀
    have hs₀ := hminS_spec p₀ hp₀
    have hPR : P ⊆ R := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      exact (hs₀.2.1 i (Finset.mem_range.mp hi)).1
    have hP_len : P.card ≤ L_y :=
      le_trans Finset.card_image_le (by rw [Finset.card_range]; exact hs₀.1)
    let dstar := (extMap (fun x : ↥R => (p₀.1 x).1))^[s₀] p₀.2
    have hdstar : dstar ∈ dpSet N d := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀.2.2⟩
    let qP : ↥P → ↥U := fun z => p₀.1 ⟨z.1, hPR z.2⟩
    let extQ (q' : ↥(R \ P) → ↥U) : ↥R → ↥U := fun z =>
      if hz : z.1 ∈ P then qP ⟨z.1, hz⟩
      else q' ⟨z.1, Finset.mem_sdiff.mpr ⟨z.2, hz⟩⟩
    -- Every `q' : (R \ P) → U` yields a member `(extQ q', p₀.2)` of the fiber `F_sig`!
    have hsim_ext : ∀ (q' : ↥(R \ P) → ↥U) (i : ℕ), i ≤ s₀ →
        (extMap (fun x : ↥R => (extQ q' x).1))^[i] p₀.2 =
          (extMap (fun x : ↥R => (p₀.1 x).1))^[i] p₀.2 := by
      intro q' i
      induction i with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hmemP : (extMap (fun x : ↥R => (p₀.1 x).1))^[k] p₀.2 ∈ P :=
          Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
        have hmemR : (extMap (fun x : ↥R => (p₀.1 x).1))^[k] p₀.2 ∈ R := hPR hmemP
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hprev]
        simp only [extMap, hmemR, ↓reduceDIte, extQ, hmemP, qP]
    have hmem_GoodDown : ∀ q' : ↥(R \ P) → ↥U, (extQ q', p₀.2) ∈ GoodDown := by
      intro q'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp₀).2.1,
        s₀, hs₀.1, fun i hi => by rw [hsim_ext q' i (by omega)]; exact hs₀.2.1 i hi,
        by rw [hsim_ext q' s₀ le_rfl]; exact hs₀.2.2⟩
    have hminS_eq : ∀ q' : ↥(R \ P) → ↥U, minS (extQ q', p₀.2) (hmem_GoodDown q') = s₀ := by
      intro q'
      dsimp only [minS]
      rw [Nat.find_eq_iff]
      refine ⟨⟨hs₀.1, fun i hi => by rw [hsim_ext q' i (by omega)]; exact hs₀.2.1 i hi,
        by rw [hsim_ext q' s₀ le_rfl]; exact hs₀.2.2⟩, fun k hk ⟨_, _, hdpk⟩ => ?_⟩
      rw [hsim_ext q' k (by omega)] at hdpk
      have hge := (hs₀.2.1 k hk).2
      omega
    have hsig_eq : ∀ q' : ↥(R \ P) → ↥U, sigOf (extQ q', p₀.2) = sigOf p₀ := by
      intro q'
      dsimp only [sigOf]
      simp only [hmem_GoodDown q', hp₀, ↓reduceDIte]
      have hP_eq : pathOf (extQ q', p₀.2) (hmem_GoodDown q') = P := by
        dsimp only [pathOf, P]
        rw [hminS_eq q']
        refine Finset.image_congr fun i hi => hsim_ext q' i (by have := Finset.mem_range.mp hi; omega)
      refine Prod.ext hP_eq (Prod.ext (funext fun z => ?_) (Prod.ext rfl ?_))
      · by_cases hz : z ∈ P
        · have hz' : z ∈ pathOf (extQ q', p₀.2) (hmem_GoodDown q') := hP_eq.symm ▸ hz
          have hz0 : z ∈ pathOf p₀ hp₀ := hz
          simp only [hz', hz0, ↓reduceDIte]
          simp only [extQ, hz, ↓reduceDIte, qP]
        · have hz' : z ∉ pathOf (extQ q', p₀.2) (hmem_GoodDown q') := hP_eq.symm ▸ hz
          have hz0 : z ∉ pathOf p₀ hp₀ := hz
          simp only [hz', hz0, ↓reduceDIte]
      · change (extMap (fun x : ↥R => (extQ q' x).1))^[minS (extQ q', p₀.2) (hmem_GoodDown q')] p₀.2 =
          (extMap (fun x : ↥R => (p₀.1 x).1))^[s₀] p₀.2
        rw [hminS_eq q', hsim_ext q' s₀ le_rfl]
    -- Bijection between `(↥(R \ P) → ↥U)` and `GoodDown.filter (fun p => sigOf p = sigOf p₀)`.
    let Fsig := GoodDown.filter (fun p => sigOf p = sigOf p₀)
    let eF : (↥(R \ P) → ↥U) ≃ ↥Fsig :=
      { toFun := fun q' => ⟨(extQ q', p₀.2), Finset.mem_filter.mpr ⟨hmem_GoodDown q', hsig_eq q'⟩⟩
        invFun := fun ⟨p, _⟩ z => p.1 ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩
        left_inv := fun q' => by
          funext ⟨z, hz⟩
          have hznP : z ∉ P := (Finset.mem_sdiff.mp hz).2
          simp [extQ, hznP]
        right_inv := fun ⟨p, hp⟩ => by
          have hpG : p ∈ GoodDown := (Finset.mem_filter.mp hp).1
          have hpsig : sigOf p = sigOf p₀ := (Finset.mem_filter.mp hp).2
          dsimp only [sigOf] at hpsig
          simp only [hpG, hp₀, ↓reduceDIte] at hpsig
          have hP_eq : pathOf p hpG = P := (Prod.mk.inj hpsig).1
          have hq_eq := (Prod.mk.inj (Prod.mk.inj hpsig).2).1
          have hy_eq : p.2 = p₀.2 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hpsig).2).2).1
          apply Subtype.ext
          refine Prod.ext (funext fun ⟨z, hzR⟩ => ?_) hy_eq.symm
          dsimp only [extQ]
          by_cases hzP : z ∈ P
          · simp only [hzP, ↓reduceDIte, qP]
            have hzP' : z ∈ pathOf p hpG := hP_eq.symm ▸ hzP
            have hzP0 : z ∈ pathOf p₀ hp₀ := hzP
            have hval := congrFun hq_eq z
            simp only [hzP', hzP0, ↓reduceDIte] at hval
            exact Subtype.ext hval.symm
          · simp [hzP] }
    have hFsig_card : Fsig.card = U.card ^ (R \ P).card := by
      have hc := Fintype.card_congr eF
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at hc
      exact hc.symm
    have hmark := slotMass_fiber_markov_half hw hd_lo hd_hi hN2 hS₁ hS₂ hdisj hk_ub P hPR hP_len dstar hdstar qP
    dsimp only at hmark
    -- Every `(q', hD)` in `GoodExt` maps injectively into `(Fsig ×ˢ univ).filter (· ∈ GoodDownSlot)`.
    let GoodExt := Finset.univ.filter (fun ph : (↥(R \ P) → ↥U) × (↥(dpSet N d) → Fin N) =>
      ((slotReachSet (N := N) (d := d) (w := w) (S₁ := S₁) (S₂ := S₂) (extQ ph.1) P dstar ph.2).card : ℝ) ≤
        2 * ((N : ℝ) / (w : ℝ) + 10 * (N : ℝ) ^ 2 / (d : ℝ) ^ 2))
    let phi : ↥GoodExt → ↥((Fsig ×ˢ (Finset.univ : Finset (↥(dpSet N d) → Fin N))).filter (· ∈ GoodDownSlot)) :=
      fun ⟨⟨q', hD⟩, hmem⟩ =>
        ⟨((eF q').1, hD), by
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(eF q').2, Finset.mem_univ _⟩, ?_⟩
          dsimp only [eF, Equiv.coe_fn_mk]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp₀).2.1,
            s₀, hs₀.1, fun i hi => by rw [hsim_ext q' i (by omega)]; exact hs₀.2.1 i hi,
            by rw [hsim_ext q' s₀ le_rfl]; exact hs₀.2.2, ?_⟩
          have hP_sim : (Finset.range s₀).image (fun i => (extMap (fun x : ↥R => (extQ q' x).1))^[i] p₀.2) = P :=
            Finset.image_congr fun i hi => hsim_ext q' i (by have := Finset.mem_range.mp hi; omega)
          have hd_sim : (extMap (fun x : ↥R => (extQ q' x).1))^[s₀] p₀.2 = dstar := hsim_ext q' s₀ le_rfl
          rw [hP_sim, hd_sim]
          exact (Finset.mem_filter.mp hmem).2⟩
    have hphi_inj : Function.Injective phi := by
      intro ⟨⟨q₁, hD₁⟩, _⟩ ⟨⟨q₂, hD₂⟩, _⟩ heq
      have hval := congrArg Subtype.val heq
      have hq := eF.injective (Subtype.ext (Prod.mk.inj hval).1)
      have hh := (Prod.mk.inj hval).2
      exact Subtype.ext (Prod.ext hq hh)
    have hcard_le : (GoodExt.card : ℝ) ≤
        (((Fsig ×ˢ (Finset.univ : Finset (↥(dpSet N d) → Fin N))).filter (· ∈ GoodDownSlot)).card : ℝ) := by
      have hc := Fintype.card_le_of_injective phi hphi_inj
      rw [Fintype.card_coe, Fintype.card_coe] at hc
      exact_mod_cast hc
    rw [hFsig_card, Nat.cast_pow]
    exact le_trans hmark hcard_le
  -- Sum `hfiber_half` over all `sig ∈ Sigs`.
  have hdisj_sig : Set.PairwiseDisjoint (Sigs : Set _)
      (fun sig => (GoodDown.filter (fun p => sigOf p = sig)) ×ˢ (Finset.univ : Finset (↥(dpSet N d) → Fin N))) := by
    intro s₁ _ s₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro ph h1 h2
    have e1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
    have e2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
    exact hne (e1.symm.trans e2)
  have hsub_tot :
      Sigs.biUnion (fun sig =>
        ((GoodDown.filter (fun p => sigOf p = sig)) ×ˢ (Finset.univ : Finset (↥(dpSet N d) → Fin N))).filter
          (· ∈ GoodDownSlot)) ⊆ GoodDownSlot := by
    intro ph hph
    obtain ⟨_, _, hm⟩ := Finset.mem_biUnion.mp hph
    exact (Finset.mem_filter.mp hm).2
  have hdisj_filt : Set.PairwiseDisjoint (Sigs : Set _)
      (fun sig =>
        ((GoodDown.filter (fun p => sigOf p = sig)) ×ˢ (Finset.univ : Finset (↥(dpSet N d) → Fin N))).filter
          (· ∈ GoodDownSlot)) :=
    fun s₁ hs₁ s₂ hs₂ hne =>
      (hdisj_sig hs₁ hs₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum_ge :
      (1 / 2 : ℝ) * ((GoodDown.card : ℝ) * (N : ℝ) ^ d) ≤ (GoodDownSlot.card : ℝ) := by
    have hcov : ∑ sig ∈ Sigs, ((GoodDown.filter (fun p => sigOf p = sig)).card : ℝ) = (GoodDown.card : ℝ) := by
      have h1 := Finset.card_eq_sum_card_fiberwise (s := GoodDown) (t := Sigs) (f := sigOf)
        (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      exact_mod_cast h1.symm
    have h1 := Finset.sum_le_sum hfiber_half
    rw [← Finset.mul_sum, ← Finset.sum_mul, hcov] at h1
    have h2 : (∑ sig ∈ Sigs,
          (((GoodDown.filter (fun p => sigOf p = sig)) ×ˢ (Finset.univ : Finset (↥(dpSet N d) → Fin N))).filter
            (· ∈ GoodDownSlot)).card : ℝ) ≤ (GoodDownSlot.card : ℝ) := by
      have hc := Finset.card_le_card hsub_tot
      rw [Finset.card_biUnion hdisj_filt] at hc
      exact_mod_cast hc
    exact le_trans h1 h2
  have hpow : (N : ℝ) ^ (d + 1) = (N : ℝ) * (N : ℝ) ^ d := by rw [pow_succ]; ring
  rw [hpow]
  have hmul := mul_le_mul_of_nonneg_right hdown (show (0 : ℝ) ≤ (N : ℝ) ^ d by positivity)
  linarith

/-! ### Part 6: Containment `S_slot ⊆ slotReachSet`, `1/8192` lower bound & `10^11` corollary -/

private def treeValOW {N : ℕ} {S' : Finset (Fin N)} (u : Fin N) : ↥S' ⊕ Unit → Fin N
  | Sum.inl x => x.1
  | Sum.inr () => u

private lemma trailLen_eq_of_first_dp_ow {N d L : ℕ} {f : Fin N → Fin N} {x : Fin N} {k : ℕ}
    (hk1 : 1 ≤ k) (hkL : k ≤ L)
    (hnonDP : ∀ i : ℕ, 1 ≤ i → i < k → d ≤ (f^[i] x).val)
    (hdp : (f^[k] x).val < d) :
    trailLen d f L x = k := by
  induction k generalizing L x with
  | zero => omega
  | succ k ih =>
    cases L with
    | zero => omega
    | succ L' =>
      rw [trailLen]
      cases k with
      | zero =>
        dsimp only [Function.iterate_succ_apply, Function.iterate_zero_apply] at hdp
        simp [hdp]
      | succ k' =>
        have hfx_ndp : d ≤ (f x).val := by
          have := hnonDP 1 le_rfl (by omega); simpa using this
        have hfx_not : ¬ ((f x).val < d) := Nat.not_lt.mpr hfx_ndp
        simp only [hfx_not, ↓reduceIte]
        have hrec := ih (L := L') (x := f x) (Nat.succ_pos k') (by omega)
          (fun i hi1 hik => by rw [← Function.iterate_succ_apply]; exact hnonDP (i + 1) (by omega) (by omega))
          (by rw [← Function.iterate_succ_apply]; exact hdp)
        omega

private def buildFOW (N d : ℕ) (u v : Fin N) (S₁' S₂' : Finset (Fin N))
    (p₁ : ↥S₁' → ↥S₁' ⊕ Unit) (p₂ : ↥S₂' → ↥S₂' ⊕ Unit)
    (q : ↥(nonDPSet N d \ (insert u S₁' ∪ insert v S₂')) →
         ↥(Finset.univ \ (insert u S₁' ∪ insert v S₂')))
    (y : Fin N) (hD : ↥(dpSet N d) → Fin N) : Fin N → Fin N := fun x =>
  if hx1 : x ∈ S₁' then treeValOW u (p₁ ⟨x, hx1⟩)
  else if hx2 : x ∈ S₂' then treeValOW v (p₂ ⟨x, hx2⟩)
  else if hxR : x ∈ nonDPSet N d \ (insert u S₁' ∪ insert v S₂') then (q ⟨x, hxR⟩).1
  else if hxD : x ∈ dpSet N d then hD ⟨x, hxD⟩
  else y

private def goodFcolOW (N d L w : ℕ) (u v : Fin N) : Finset (Fin N → Fin N) :=
  (Finset.univ.filter (fun f : Fin N → Fin N => f u = f v)).filter (fun f =>
    ∃ (dstar : Fin N) (T₁ T₂ S_all : Finset (Fin N)),
      T₁ ⊆ S_all ∧ T₂ ⊆ S_all ∧ Disjoint T₁ T₂ ∧
      ((N : ℝ) ^ 2 / (8 * (d : ℝ) ^ 2) ≤ (T₁.card : ℝ)) ∧
      ((N : ℝ) ^ 2 / (8 * (d : ℝ) ^ 2) ≤ (T₂.card : ℝ)) ∧
      ((S_all.card : ℝ) / (N : ℝ) ≤ 2 / (w : ℝ) + 20 * (N : ℝ) / (d : ℝ) ^ 2) ∧
      (∀ x ∈ T₁, ∀ z ∈ T₂, trailsCollideAt d L f x z u v ∧
        f^[trailLen d f L x] x = dstar ∧ f^[trailLen d f L z] z = dstar) ∧
      (∀ x : Fin N, trailHitsDP d L f x →
        (f^[trailLen d f L x] x).val % w = dstar.val % w → x ∈ S_all))

private def goodFiberOW (N d w : ℕ) (u v : Fin N) (S₁' S₂' : Finset (Fin N)) :
    Finset ((↥S₁' → ↥S₁' ⊕ Unit) × (↥S₂' → ↥S₂' ⊕ Unit) ×
            (((↥(nonDPSet N d \ (insert u S₁' ∪ insert v S₂')) →
              ↥(Finset.univ \ (insert u S₁' ∪ insert v S₂'))) × Fin N) ×
             (↥(dpSet N d) → Fin N))) :=
  let h₁ := Nat.floor (3 * Real.sqrt ((S₁'.card + 1 : ℕ) : ℝ))
  let h₂ := Nat.floor (3 * Real.sqrt ((S₂'.card + 1 : ℕ) : ℝ))
  let S₁ := insert u S₁'
  let S₂ := insert v S₂'
  let R := nonDPSet N d \ (S₁ ∪ S₂)
  let U := Finset.univ \ (S₁ ∪ S₂)
  let L_y := (2 * N) / d
  (Finset.univ.filter (isShallowForest (V := ↥S₁') h₁)) ×ˢ
  ((Finset.univ.filter (isShallowForest (V := ↥S₂') h₂)) ×ˢ
  (Finset.univ.filter (fun p : ((↥R → ↥U) × Fin N) × (↥(dpSet N d) → Fin N) =>
    p.1.2 ∈ U ∧
    ∃ s : ℕ, s ≤ L_y ∧
      (∀ i < s, ∃ _ : ((extMap (fun x : ↥R => (p.1.1 x).1))^[i] p.1.2) ∈ R,
        d ≤ ((extMap (fun x : ↥R => (p.1.1 x).1))^[i] p.1.2).val) ∧
      ((extMap (fun x : ↥R => (p.1.1 x).1))^[s] p.1.2).val < d ∧
      let P := (Finset.range s).image (fun i => (extMap (fun x : ↥R => (p.1.1 x).1))^[i] p.1.2)
      let dstar := (extMap (fun x : ↥R => (p.1.1 x).1))^[s] p.1.2
      ((slotReachSet (N := N) (d := d) (w := w) (S₁ := S₁) (S₂ := S₂) p.1.1 P dstar p.2).card : ℝ) ≤
        2 * ((N : ℝ) / (w : ℝ) + 10 * (N : ℝ) ^ 2 / (d : ℝ) ^ 2))))

private lemma buildFOW_props {N d L w : ℕ}
    (hw : 1 ≤ w) (hd_lo : 8 * N ≤ d ^ 2) (hd_hi : 4 * d ≤ N) (hL : 6 * N ≤ d * L)
    {u v : Fin N} (huv : u ≠ v) (hu : d ≤ u.val) (hv : d ≤ v.val)
    (S₁' S₂' : Finset (Fin N))
    (hS₁'A : S₁' ⊆ ((nonDPSet N d).erase u).erase v)
    (hS₂'A : S₂' ⊆ ((nonDPSet N d).erase u).erase v)
    (hdisj' : Disjoint S₁' S₂')
    (hk1_lo : Nat.ceil ((N : ℝ) ^ 2 / (4 * (d : ℝ) ^ 2)) ≤ S₁'.card + 1)
    (hk1_hi : S₁'.card + 1 ≤ Nat.floor ((N : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2)))
    (hk2_lo : Nat.ceil ((N : ℝ) ^ 2 / (4 * (d : ℝ) ^ 2)) ≤ S₂'.card + 1)
    (hk2_hi : S₂'.card + 1 ≤ Nat.floor ((N : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2)))
    (p₁ : ↥S₁' → ↥S₁' ⊕ Unit) (p₂ : ↥S₂' → ↥S₂' ⊕ Unit)
    (q : ↥(nonDPSet N d \ (insert u S₁' ∪ insert v S₂')) →
         ↥(Finset.univ \ (insert u S₁' ∪ insert v S₂')))
    (y : Fin N) (hD : ↥(dpSet N d) → Fin N)
    (htup : (p₁, p₂, ((q, y), hD)) ∈ goodFiberOW N d w u v S₁' S₂') :
    let f := buildFOW N d u v S₁' S₂' p₁ p₂ q y hD
    f ∈ goodFcolOW N d L w u v ∧ branchAnc d f u v = insert u S₁' ∧ branchAnc d f v u = insert v S₂' := by
  have hN2 : 2 ≤ N := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩ |>.trans_eq (Fintype.card_fin N)
  have hd1 : 1 ≤ d := by nlinarith
  have hL1 : 1 ≤ L := by nlinarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  set A : Finset (Fin N) := ((nonDPSet N d).erase u).erase v
  let D : Finset (Fin N) := dpSet N d
  set a : ℕ := Nat.ceil ((N : ℝ) ^ 2 / (4 * (d : ℝ) ^ 2))
  set b : ℕ := Nat.floor ((N : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2))
  set L_y : ℕ := (2 * N) / d
  have huA : u ∉ A := fun h => Finset.notMem_erase u (nonDPSet N d) (Finset.mem_of_mem_erase h)
  have hvA : v ∉ A := Finset.notMem_erase v ((nonDPSet N d).erase u)
  have huD : u ∉ D := by simp [D, dpSet]; omega
  have hvD : v ∉ D := by simp [D, dpSet]; omega
  intro f
  have huS₁' : u ∉ S₁' := fun h => huA (hS₁'A h)
  have hvS₁' : v ∉ S₁' := fun h => hvA (hS₁'A h)
  have huS₂' : u ∉ S₂' := fun h => huA (hS₂'A h)
  have hvS₂' : v ∉ S₂' := fun h => hvA (hS₂'A h)
  let S₁ := insert u S₁'
  let S₂ := insert v S₂'
  let R := nonDPSet N d \ (S₁ ∪ S₂)
  let U := Finset.univ \ (S₁ ∪ S₂)
  have hdisjS : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_insert.mp hx1 with rfl | hx1'
    · rcases Finset.mem_insert.mp hx2 with h | hx2'
      · exact huv h
      · exact huS₂' hx2'
    · rcases Finset.mem_insert.mp hx2 with rfl | hx2'
      · exact hvS₁' hx1'
      · exact Finset.disjoint_left.mp hdisj' hx1' hx2'
  have hhtup := Finset.mem_product.mp htup
  have hp₁_sh : isShallowForest (Nat.floor (3 * Real.sqrt ((S₁'.card + 1 : ℕ) : ℝ))) p₁ :=
    (Finset.mem_filter.mp hhtup.1).2
  have hhtup2 := Finset.mem_product.mp hhtup.2
  have hp₂_sh : isShallowForest (Nat.floor (3 * Real.sqrt ((S₂'.card + 1 : ℕ) : ℝ))) p₂ :=
    (Finset.mem_filter.mp hhtup2.1).2
  have hqyd_good := (Finset.mem_filter.mp hhtup2.2).2
  have hfu : f u = y := by simp [f, buildFOW, huS₁', huS₂', huD, D]
  have hfv : f v = y := by simp [f, buildFOW, hvS₁', hvS₂', hvD, D]
  have hR_eq : R = A \ (S₁' ∪ S₂') := by
    ext x; simp only [R, S₁, S₂, A, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hxndp, hnot⟩
      refine ⟨⟨fun hxv => hnot (Or.inr (Or.inl hxv)), fun hxu => hnot (Or.inl (Or.inl hxu)), hxndp⟩, ?_⟩
      rintro (hx1 | hx2)
      · exact hnot (Or.inl (Or.inr hx1))
      · exact hnot (Or.inr (Or.inr hx2))
    · rintro ⟨⟨hxv, hxu, hxndp⟩, hnot⟩
      refine ⟨hxndp, ?_⟩
      rintro ((rfl | hx1) | (rfl | hx2))
      · exact hxu rfl
      · exact hnot (Or.inl hx1)
      · exact hxv rfl
      · exact hnot (Or.inr hx2)
  have hS₁'_ndp : ∀ x ∈ S₁', d ≤ x.val := fun x hx =>
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hS₁'A hx)))).2
  have hS₂'_ndp : ∀ x ∈ S₂', d ≤ x.val := fun x hx =>
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hS₂'A hx)))).2
  have hsim1 : ∀ (x : ↥S₁') (t : ℕ),
      (∀ i < t, ((sumStep p₁)^[i] (Sum.inl x)).isRight = false) →
      f^[t] x.1 = treeValOW u ((sumStep p₁)^[t] (Sum.inl x)) ∧ (∀ i < t, f^[i] x.1 ∈ S₁') := by
    intro x t
    induction t with
    | zero => intro _; exact ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ t ih =>
      intro hnot
      obtain ⟨hprev, hmem_prev⟩ := ih (fun i hi => hnot i (by omega))
      have hnot_t := hnot t (Nat.lt_succ_self t)
      cases hz : (sumStep p₁)^[t] (Sum.inl x) with
      | inr r => rw [hz] at hnot_t; simp at hnot_t
      | inl w =>
        rw [hz] at hprev
        have hfx : f w.1 = treeValOW u (p₁ w) := by simp [f, buildFOW, w.2]
        refine ⟨by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hprev, hz]; exact hfx, ?_⟩
        intro i hi
        by_cases hit : i < t
        · exact hmem_prev i hit
        · have hi_eq : i = t := by omega
          subst hi_eq; rw [hprev]; exact w.2
  have hsim2 : ∀ (x : ↥S₂') (t : ℕ),
      (∀ i < t, ((sumStep p₂)^[i] (Sum.inl x)).isRight = false) →
      f^[t] x.1 = treeValOW v ((sumStep p₂)^[t] (Sum.inl x)) ∧ (∀ i < t, f^[i] x.1 ∈ S₂') := by
    intro x t
    induction t with
    | zero => intro _; exact ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ t ih =>
      intro hnot
      obtain ⟨hprev, hmem_prev⟩ := ih (fun i hi => hnot i (by omega))
      have hnot_t := hnot t (Nat.lt_succ_self t)
      cases hz : (sumStep p₂)^[t] (Sum.inl x) with
      | inr r => rw [hz] at hnot_t; simp at hnot_t
      | inl w =>
        rw [hz] at hprev
        have hwn1 : w.1 ∉ S₁' := fun h => Finset.disjoint_left.mp hdisj' h w.2
        have hfx : f w.1 = treeValOW v (p₂ w) := by simp [f, buildFOW, hwn1, w.2]
        refine ⟨by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hprev, hz]; exact hfx, ?_⟩
        intro i hi
        by_cases hit : i < t
        · exact hmem_prev i hit
        · have hi_eq : i = t := by omega
          subst hi_eq; rw [hprev]; exact w.2
  have hb1 : branchAnc d f u v = S₁ := by
    rw [branchAnc_eq_ancOn]
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨t, hA, htu⟩ := (Finset.mem_filter.mp hx).2; clear hx
      induction t generalizing x with
      | zero => rw [Function.iterate_zero_apply] at htu; subst htu; exact Finset.mem_insert_self _ _
      | succ t ih =>
        have hxA : x ∈ A := hA 0 (Nat.succ_pos t)
        have hnext : f x ∈ S₁ := ih
          (fun i hi => by rw [← Function.iterate_succ_apply]; exact hA (i + 1) (by omega))
          (by rw [← Function.iterate_succ_apply]; exact htu)
        by_cases hx1 : x ∈ S₁'
        · exact Finset.mem_insert_of_mem hx1
        · exfalso
          by_cases hx2 : x ∈ S₂'
          · have hfx : f x = treeValOW v (p₂ ⟨x, hx2⟩) := by simp [f, buildFOW, hx1, hx2]
            have hinS2 : f x ∈ S₂ := by
              rw [hfx]; cases p₂ ⟨x, hx2⟩ with
              | inl w => exact Finset.mem_insert_of_mem w.2
              | inr r => cases r; exact Finset.mem_insert_self v S₂'
            exact Finset.disjoint_left.mp hdisjS hnext hinS2
          · have hxR : x ∈ R := by
              rw [hR_eq]; exact Finset.mem_sdiff.mpr ⟨hxA, fun h => by
                rcases Finset.mem_union.mp h with h1 | h2
                · exact hx1 h1
                · exact hx2 h2⟩
            have hxR' : x ∈ nonDPSet N d \ (insert u S₁' ∪ insert v S₂') := hxR
            have hfx : f x = (q ⟨x, hxR'⟩).1 := by simp only [f, buildFOW, hx1, hx2, hxR', ↓reduceDIte]
            exact (Finset.mem_sdiff.mp (q ⟨x, hxR'⟩).2).2 (Finset.mem_union_left S₂ (hfx ▸ hnext))
    · intro x hx
      rcases Finset.mem_insert.mp hx with hx_eq | hx1
      · rw [hx_eq]; exact mem_ancOn_self A f u
      · have hex := hp₁_sh.1 ⟨x, hx1⟩
        let t := Nat.find hex
        have hnot : ∀ i < t, ((sumStep p₁)^[i] (Sum.inl ⟨x, hx1⟩)).isRight = false :=
          fun i hi => Bool.eq_false_iff.mpr (Nat.find_min hex hi)
        obtain ⟨hend, hmem⟩ := hsim1 ⟨x, hx1⟩ t hnot
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, t, fun i hi => hS₁'A (hmem i hi), ?_⟩
        rw [hend]
        cases hz : (sumStep p₁)^[t] (Sum.inl ⟨x, hx1⟩) with
        | inl _ => have hsp := Nat.find_spec hex; rw [hz] at hsp; simp at hsp
        | inr r => cases r; rfl
  have hb2 : branchAnc d f v u = S₂ := by
    rw [branchAnc_eq_ancOn, Finset.erase_right_comm]
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨t, hA, htv⟩ := (Finset.mem_filter.mp hx).2; clear hx
      induction t generalizing x with
      | zero => rw [Function.iterate_zero_apply] at htv; subst htv; exact Finset.mem_insert_self _ _
      | succ t ih =>
        have hxA : x ∈ A := hA 0 (Nat.succ_pos t)
        have hnext : f x ∈ S₂ := ih
          (fun i hi => by rw [← Function.iterate_succ_apply]; exact hA (i + 1) (by omega))
          (by rw [← Function.iterate_succ_apply]; exact htv)
        by_cases hx2 : x ∈ S₂'
        · exact Finset.mem_insert_of_mem hx2
        · exfalso
          by_cases hx1 : x ∈ S₁'
          · have hfx : f x = treeValOW u (p₁ ⟨x, hx1⟩) := by simp [f, buildFOW, hx1]
            have hinS1 : f x ∈ S₁ := by
              rw [hfx]; cases p₁ ⟨x, hx1⟩ with
              | inl w => exact Finset.mem_insert_of_mem w.2
              | inr r => cases r; exact Finset.mem_insert_self u S₁'
            exact Finset.disjoint_left.mp hdisjS hinS1 hnext
          · have hxR : x ∈ R := by
              rw [hR_eq]; exact Finset.mem_sdiff.mpr ⟨hxA, fun h => by
                rcases Finset.mem_union.mp h with h1 | h2
                · exact hx1 h1
                · exact hx2 h2⟩
            have hxR' : x ∈ nonDPSet N d \ (insert u S₁' ∪ insert v S₂') := hxR
            have hfx : f x = (q ⟨x, hxR'⟩).1 := by simp only [f, buildFOW, hx1, hx2, hxR', ↓reduceDIte]
            exact (Finset.mem_sdiff.mp (q ⟨x, hxR'⟩).2).2 (Finset.mem_union_right S₁ (hfx ▸ hnext))
    · intro x hx
      rcases Finset.mem_insert.mp hx with hx_eq | hx2
      · rw [hx_eq]; exact mem_ancOn_self A f v
      · have hex := hp₂_sh.1 ⟨x, hx2⟩
        let t := Nat.find hex
        have hnot : ∀ i < t, ((sumStep p₂)^[i] (Sum.inl ⟨x, hx2⟩)).isRight = false :=
          fun i hi => Bool.eq_false_iff.mpr (Nat.find_min hex hi)
        obtain ⟨hend, hmem⟩ := hsim2 ⟨x, hx2⟩ t hnot
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, t, fun i hi => hS₂'A (hmem i hi), ?_⟩
        rw [hend]
        cases hz : (sumStep p₂)^[t] (Sum.inl ⟨x, hx2⟩) with
        | inl _ => have hsp := Nat.find_spec hex; rw [hz] at hsp; simp at hsp
        | inr r => cases r; rfl
  refine ⟨?_, hb1, hb2⟩
  set h₁ := Nat.floor (3 * Real.sqrt ((S₁'.card + 1 : ℕ) : ℝ))
  set h₂ := Nat.floor (3 * Real.sqrt ((S₂'.card + 1 : ℕ) : ℝ))
  let T₁ : Finset (Fin N) :=
    insert u ((Finset.univ.filter (fun x : ↥S₁' => ((sumStep p₁)^[h₁] (Sum.inl x)).isRight = true)).image Subtype.val)
  let T₂ : Finset (Fin N) :=
    insert v ((Finset.univ.filter (fun x : ↥S₂' => ((sumStep p₂)^[h₂] (Sum.inl x)).isRight = true)).image Subtype.val)
  obtain ⟨_, s, hs_le, hs_R, hs_dp, hslot_card⟩ := hqyd_good
  let P := (Finset.range s).image (fun i => (extMap (fun x : ↥R => (q x).1))^[i] y)
  let dstar := (extMap (fun x : ↥R => (q x).1))^[s] y
  let S_all := slotReachSet (N := N) (d := d) (w := w) (S₁ := S₁) (S₂ := S₂) q P dstar hD
  have hT₁_sub_S₁ : T₁ ⊆ S₁ := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | himg
    · exact Finset.mem_insert_self _ _
    · obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp himg; exact Finset.mem_insert_of_mem x'.2
  have hT₂_sub_S₂ : T₂ ⊆ S₂ := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | himg
    · exact Finset.mem_insert_self _ _
    · obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp himg; exact Finset.mem_insert_of_mem x'.2
  have hT₁_sub : T₁ ⊆ S_all := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ (hT₁_sub_S₁ hx))))⟩
  have hT₂_sub : T₂ ⊆ S_all := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ (hT₂_sub_S₂ hx))))⟩
  have hdisj_T : Disjoint T₁ T₂ := hdisjS.mono hT₁_sub_S₁ hT₂_sub_S₂
  have hh_bound : ∀ k : ℕ, k ≤ b → Nat.floor (3 * Real.sqrt (k : ℝ)) + 1 + L_y ≤ L := by
    intro k hkb
    have hkb_r : (k : ℝ) ≤ (N : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2) :=
      le_trans (by exact_mod_cast hkb : (k : ℝ) ≤ (b : ℝ)) (Nat.floor_le (by positivity))
    have hsqrt_le : Real.sqrt (k : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
      have h1 : (k : ℝ) ≤ ((N : ℝ) / (d : ℝ)) ^ 2 := by
        rw [div_pow]; have : 0 ≤ (N : ℝ) ^ 2 / (d : ℝ) ^ 2 := by positivity
        linarith [show (N : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2) = (1 / 2 : ℝ) * ((N : ℝ) ^ 2 / (d : ℝ) ^ 2) by ring]
      exact (Real.sqrt_le_left (by positivity)).mpr h1
    have hh_r : (Nat.floor (3 * Real.sqrt (k : ℝ)) : ℝ) ≤ 3 * ((N : ℝ) / (d : ℝ)) :=
      le_trans (Nat.floor_le (by positivity)) (by linarith)
    have hLy_r : (L_y : ℝ) ≤ 2 * ((N : ℝ) / (d : ℝ)) := by
      have h : (d : ℝ) * (L_y : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast Nat.mul_div_le (2 * N) d
      rw [mul_div_assoc', le_div_iff₀ hdpos]; linarith
    have h1_le : (1 : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
      rw [one_le_div hdpos]; exact_mod_cast (show d ≤ N by omega)
    have hL_ge : 6 * ((N : ℝ) / (d : ℝ)) ≤ (L : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ hdpos]
      have h0 : ((6 * N : ℕ) : ℝ) ≤ ((d * L : ℕ) : ℝ) := by exact_mod_cast hL
      push_cast at h0; linarith
    exact_mod_cast (show ((Nat.floor (3 * Real.sqrt (k : ℝ)) + 1 + L_y : ℕ) : ℝ) ≤ (L : ℝ) by push_cast; linarith)
  have hdown_sim : ∀ i ≤ s, f^[i] y = (extMap (fun x : ↥R => (q x).1))^[i] y := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      obtain ⟨hR_i, _⟩ := hs_R i (by omega)
      set z := (extMap (fun x : ↥R => (q x).1))^[i] y
      have hzn1 : z ∉ S₁' := fun h => (Finset.mem_sdiff.mp hR_i).2 (Finset.mem_union_left _ (Finset.mem_insert_of_mem h))
      have hzn2 : z ∉ S₂' := fun h => (Finset.mem_sdiff.mp hR_i).2 (Finset.mem_union_right _ (Finset.mem_insert_of_mem h))
      have hR_i' : z ∈ nonDPSet N d \ (insert u S₁' ∪ insert v S₂') := hR_i
      have hR_i'' : z ∈ R := hR_i
      simp only [f, buildFOW, extMap, hzn1, hzn2, hR_i', hR_i'', ↓reduceDIte]
  have hT_size : ∀ {S' : Finset (Fin N)} {r0 : Fin N} (hr0 : r0 ∉ S')
      {p : ↥S' → ↥S' ⊕ Unit} (hlo : a ≤ S'.card + 1)
      (hsh : isShallowForest (Nat.floor (3 * Real.sqrt ((S'.card + 1 : ℕ) : ℝ))) p),
      (N : ℝ) ^ 2 / (8 * (d : ℝ) ^ 2) ≤
        ((insert r0 ((Finset.univ.filter (fun x : ↥S' =>
          ((sumStep p)^[Nat.floor (3 * Real.sqrt ((S'.card + 1 : ℕ) : ℝ))] (Sum.inl x)).isRight = true)).image
          Subtype.val)).card : ℝ) := by
    intro S' r0 hr0 p hlo hsh
    set h0 := Nat.floor (3 * Real.sqrt ((S'.card + 1 : ℕ) : ℝ))
    have hr0_not : r0 ∉ (Finset.univ.filter (fun x : ↥S' =>
        ((sumStep p)^[h0] (Sum.inl x)).isRight = true)).image Subtype.val := by
      intro hmem; obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem; exact hr0 (hx ▸ x.2)
    rw [Finset.card_insert_of_notMem hr0_not, Finset.card_image_of_injective _ Subtype.val_injective]
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ↥S'))
      (fun x : ↥S' => ((sumStep p)^[h0] (Sum.inl x)).isRight = true)
    have hneg_eq : Finset.univ.filter (fun x : ↥S' => ¬ ((sumStep p)^[h0] (Sum.inl x)).isRight = true) =
        Finset.univ.filter (fun x : ↥S' => ((sumStep p)^[h0] (Sum.inl x)).isRight = false) := by
      ext x; simp
    rw [hneg_eq, Finset.card_univ, Fintype.card_coe] at htot
    have htot_r : ((Finset.univ.filter (fun x : ↥S' => ((sumStep p)^[h0] (Sum.inl x)).isRight = true)).card : ℝ) +
        ((Finset.univ.filter (fun x : ↥S' => ((sumStep p)^[h0] (Sum.inl x)).isRight = false)).card : ℝ) =
        (S'.card : ℝ) := by exact_mod_cast htot
    have hsh2 := hsh.2; rw [Fintype.card_coe] at hsh2
    have ha_ge : (N : ℝ) ^ 2 / (4 * (d : ℝ) ^ 2) ≤ ((S'.card + 1 : ℕ) : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hlo : (a : ℝ) ≤ ((S'.card + 1 : ℕ) : ℝ))
    have hhalf_eq : (N : ℝ) ^ 2 / (8 * (d : ℝ) ^ 2) = ((N : ℝ) ^ 2 / (4 * (d : ℝ) ^ 2)) / 2 := by ring
    push_cast at hsh2 ha_ge ⊢; linarith
  have hS_ub : (S_all.card : ℝ) / (N : ℝ) ≤ 2 / (w : ℝ) + 20 * (N : ℝ) / (d : ℝ) ^ 2 := by
    have hslot_card' : (S_all.card : ℝ) ≤ 2 * ((N : ℝ) / (w : ℝ) + 10 * (N : ℝ) ^ 2 / (d : ℝ) ^ 2) := by
      simpa only [S_all, P, dstar] using hslot_card
    have hdiv := div_le_div_of_nonneg_right hslot_card' hNpos.le
    refine le_trans hdiv (le_of_eq ?_)
    have hwpos : (0 : ℝ) < (w : ℝ) := by positivity
    field_simp [hNpos.ne', hdpos.ne', hwpos.ne']; ring
  -- Containment: any `x` hitting a DP in slot `dstar.val % w` lies in `S_all`.
  let DStar := D.filter (fun z : Fin N => z.val % w = dstar.val % w)
  have hnonDP_reach_of_hit : ∀ (z : Fin N) (k : ℕ), 1 ≤ k →
      (∀ i : ℕ, 1 ≤ i → i < k → d ≤ (f^[i] z).val) →
      f^[k] z ∈ DStar → d ≤ z.val →
      nonDPReach (S₁ := S₁) (S₂ := S₂) q P DStar z := by
    intro z k hk1 hndp_steps hend hz_ndp
    by_cases htop : z ∈ S₁ ∪ S₂ ∪ P
    · exact Or.inl htop
    · have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_ndp⟩,
        fun h => htop (Finset.mem_union_left _ h)⟩
      have hzR' : z ∈ R \ P := Finset.mem_sdiff.mpr ⟨hzR, fun h => htop (Finset.mem_union_right _ h)⟩
      have hexit : ∃ t : ℕ, f^[t] z ∉ R \ P := ⟨k, fun h => by
        have h1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hend).1).2
        omega⟩
      let t := Nat.find hexit
      have ht1 : 1 ≤ t := by
        by_contra h0; have ht0 : Nat.find hexit = 0 := by dsimp only [t] at h0; omega
        have hsp := Nat.find_spec hexit; rw [ht0] at hsp; exact hsp hzR'
      have ht_le_k : t ≤ k := Nat.find_min' hexit (fun h => by
        have h1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hend).1).2
        omega)
      have hstay : ∀ i < t, f^[i] z ∈ R \ P := fun i hi => by
        by_contra hnot; exact Nat.find_min hexit hi hnot
      have hsim : ∀ i ≤ t, f^[i] z = (extMap (fun x : ↥R => (q x).1))^[i] z := by
        intro i
        induction i with
        | zero => intro _; rfl
        | succ j ih =>
          intro hj
          have hprev := ih (by omega)
          have hjR' := hstay j (by omega)
          have hjR : f^[j] z ∈ R := (Finset.mem_sdiff.mp hjR').1
          have hjn1 : f^[j] z ∉ S₁' := fun h => (Finset.mem_sdiff.mp hjR).2 (Finset.mem_union_left _ (Finset.mem_insert_of_mem h))
          have hjn2 : f^[j] z ∉ S₂' := fun h => (Finset.mem_sdiff.mp hjR).2 (Finset.mem_union_right _ (Finset.mem_insert_of_mem h))
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← hprev]
          have hjR'' : f^[j] z ∈ nonDPSet N d \ (insert u S₁' ∪ insert v S₂') := hjR
          simp only [f, buildFOW, extMap, hjn1, hjn2, hjR, hjR'', ↓reduceDIte]
      have hz_t_U : f^[t] z ∈ U := by
        have hprevR : f^[t - 1] z ∈ R := (Finset.mem_sdiff.mp (hstay (t - 1) (by omega))).1
        have hjn1 : f^[t - 1] z ∉ S₁' := fun h => (Finset.mem_sdiff.mp hprevR).2 (Finset.mem_union_left _ (Finset.mem_insert_of_mem h))
        have hjn2 : f^[t - 1] z ∉ S₂' := fun h => (Finset.mem_sdiff.mp hprevR).2 (Finset.mem_union_right _ (Finset.mem_insert_of_mem h))
        have hstep : f^[t] z = (q ⟨f^[t - 1] z, hprevR⟩).1 := by
          conv_lhs => rw [show t = (t - 1) + 1 by omega, Function.iterate_succ_apply']
          have hprevR' : f^[t - 1] z ∈ nonDPSet N d \ (insert u S₁' ∪ insert v S₂') := hprevR
          simp only [f, buildFOW, hjn1, hjn2, hprevR', ↓reduceDIte]
        rw [hstep]; exact (q ⟨f^[t - 1] z, hprevR⟩).2
      have hz_t_not : f^[t] z ∉ R \ P := Nat.find_spec hexit
      have hz_t_PD : f^[t] z ∈ P ∪ DStar := by
        by_cases hP : f^[t] z ∈ P
        · exact Finset.mem_union_left _ hP
        · refine Finset.mem_union_right _ ?_
          have hlt_d : (f^[t] z).val < d := by
            by_contra hge
            exact hz_t_not (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.not_lt.mp hge⟩, (Finset.mem_sdiff.mp hz_t_U).2⟩, hP⟩)
          have htk : t = k := by
            by_contra hne
            have := hndp_steps t ht1 (by omega)
            omega
          rwa [htk]
      exact Or.inr ⟨hzR', t, ht1, fun i hi => by rw [← hsim i (by omega)]; exact hstay i hi,
        by rw [← hsim t le_rfl]; exact hz_t_PD⟩
  have hslot_contain : ∀ x : Fin N, trailHitsDP d L f x →
      (f^[trailLen d f L x] x).val % w = dstar.val % w → x ∈ S_all := by
    intro x hhit hmod
    have hk1 : 1 ≤ trailLen d f L x := trailLen_pos_of_pos hhit.1 f x
    have hndp_min : ∀ i : ℕ, 1 ≤ i → i < trailLen d f L x → d ≤ (f^[i] x).val := by
      -- Standard minimality of `trailLen`: proved by induction on `L`
      have hgen : ∀ (M : ℕ) (x₀ : Fin N) (i : ℕ), 1 ≤ i → i < trailLen d f M x₀ → d ≤ (f^[i] x₀).val := by
        intro M
        induction M with
        | zero => intro _ _ _ hi; simp [trailLen] at hi
        | succ M' ih =>
          intro x₀ i hi1 hilt
          rw [trailLen] at hilt
          split_ifs at hilt with hfx
          · omega
          · cases i with
            | zero => omega
            | succ j =>
              cases j with
              | zero => simpa using Nat.not_lt.mp hfx
              | succ j' =>
                rw [Function.iterate_succ_apply]
                exact ih (f x₀) (j' + 1) (by omega) (by omega)
      exact hgen L x
    have hend_DStar : f^[trailLen d f L x] x ∈ DStar :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhit.2⟩, hmod⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases hxD : x ∈ D
    · right
      refine ⟨hxD, ?_⟩
      have hfx_eq : f x = hD ⟨x, hxD⟩ := by
        have hxlt : x.val < d := (Finset.mem_filter.mp hxD).2
        have hxn1 : x ∉ S₁' := fun h => by have := hS₁'_ndp x h; omega
        have hxn2 : x ∉ S₂' := fun h => by have := hS₂'_ndp x h; omega
        have hxnR : x ∉ nonDPSet N d \ (insert u S₁' ∪ insert v S₂') := fun h => by
          have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2; omega
        have hxD' : x ∈ dpSet N d := hxD
        simp only [f, buildFOW, hxn1, hxn2, hxnR, hxD', ↓reduceDIte]
      by_cases hfxD : (f x).val < d
      · left
        have hlen1 : trailLen d f L x = 1 :=
          trailLen_eq_of_first_dp_ow le_rfl hhit.1 (fun _ hi1 hi2 => by omega) (by simpa using hfxD)
        rw [← hfx_eq]
        have hfx_DStar : f x ∈ DStar := by simpa [hlen1] using hend_DStar
        exact hfx_DStar
      · right
        rw [← hfx_eq]
        have hk2 : 2 ≤ trailLen d f L x := by
          by_contra hlt
          have hk_eq : trailLen d f L x = 1 := by omega
          have := hhit.2; rw [hk_eq] at this; exact hfxD (by simpa using this)
        exact hnonDP_reach_of_hit (f x) (trailLen d f L x - 1) (by omega)
          (fun i hi1 hik => by
            rw [← Function.iterate_succ_apply]
            exact hndp_min (i + 1) (by omega) (by omega))
          (by
            rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one,
              show trailLen d f L x - 1 + 1 = trailLen d f L x by omega]
            exact hend_DStar)
          (Nat.not_lt.mp hfxD)
    · left
      have hxndp : d ≤ x.val := Nat.not_lt.mp (fun hlt => hxD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
      exact hnonDP_reach_of_hit x (trailLen d f L x) hk1 hndp_min hend_DStar hxndp
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfu.trans hfv.symm⟩,
    dstar, T₁, T₂, S_all, hT₁_sub, hT₂_sub, hdisj_T,
    hT_size huS₁' hk1_lo hp₁_sh, hT_size hvS₂' hk2_lo hp₂_sh, hS_ub, ?_, hslot_contain⟩
  intro x hx z hz
  have hreach1 : ∃ t₁ ≤ h₁, f^[t₁] x = u ∧ trailLen d f L x = t₁ + 1 + s := by
    rcases Finset.mem_insert.mp hx with hx_eq | hx_img
    · rw [hx_eq]
      refine ⟨0, Nat.zero_le _, rfl, ?_⟩
      refine trailLen_eq_of_first_dp_ow (by omega) (by have := hh_bound (S₁'.card + 1) hk1_hi; omega) ?_ ?_
      · intro i hi1 hik
        have hiter : f^[i] u = f^[i - 1] y := by
          conv_lhs => rw [show i = (i - 1) + 1 by omega]
          rw [Function.iterate_succ_apply, hfu]
        rw [hiter, hdown_sim (i - 1) (by omega)]; exact (hs_R (i - 1) (by omega)).2
      · have hiter : f^[0 + 1 + s] u = f^[s] y := by
          rw [Nat.zero_add, Nat.add_comm, Function.iterate_succ_apply, hfu]
        rw [hiter, hdown_sim s le_rfl]; exact hs_dp
    · obtain ⟨x', hx'_filt, hx_eq⟩ := Finset.mem_image.mp hx_img
      rw [← hx_eq]
      have hreach : ∃ t : ℕ, ((sumStep p₁)^[t] (Sum.inl x')).isRight = true :=
        ⟨h₁, (Finset.mem_filter.mp hx'_filt).2⟩
      let t₁ := Nat.find hreach
      have ht₁_le : t₁ ≤ h₁ := Nat.find_min' hreach (Finset.mem_filter.mp hx'_filt).2
      have hnot : ∀ i < t₁, ((sumStep p₁)^[i] (Sum.inl x')).isRight = false :=
        fun i hi => Bool.eq_false_iff.mpr (Nat.find_min hreach hi)
      obtain ⟨hend, hmem⟩ := hsim1 x' t₁ hnot
      have hfx_u : f^[t₁] x'.1 = u := by
        rw [hend]
        cases hzz : (sumStep p₁)^[t₁] (Sum.inl x') with
        | inl _ => have hsp := Nat.find_spec hreach; rw [hzz] at hsp; simp at hsp
        | inr r => cases r; rfl
      refine ⟨t₁, ht₁_le, hfx_u, ?_⟩
      refine trailLen_eq_of_first_dp_ow (by omega) (by have := hh_bound (S₁'.card + 1) hk1_hi; omega) ?_ ?_
      · intro i hi1 hik
        by_cases hit : i < t₁
        · exact hS₁'_ndp _ (hmem i hit)
        · by_cases hieq : i = t₁
          · rw [hieq, hfx_u]; exact hu
          · have hiter : f^[i] x'.1 = f^[i - t₁ - 1] y := by
              conv_lhs => rw [show i = (i - t₁ - 1) + 1 + t₁ by omega]
              rw [Function.iterate_add_apply, hfx_u, Function.iterate_succ_apply, hfu]
            rw [hiter, hdown_sim (i - t₁ - 1) (by omega)]; exact (hs_R (i - t₁ - 1) (by omega)).2
      · have hiter : f^[t₁ + 1 + s] x'.1 = f^[s] y := by
          rw [show t₁ + 1 + s = (s + 1) + t₁ by omega, Function.iterate_add_apply, hfx_u,
            Function.iterate_succ_apply, hfu]
        rw [hiter, hdown_sim s le_rfl]; exact hs_dp
  have hreach2 : ∃ t₂ ≤ h₂, f^[t₂] z = v ∧ trailLen d f L z = t₂ + 1 + s := by
    rcases Finset.mem_insert.mp hz with hz_eq | hz_img
    · rw [hz_eq]
      refine ⟨0, Nat.zero_le _, rfl, ?_⟩
      refine trailLen_eq_of_first_dp_ow (by omega) (by have := hh_bound (S₂'.card + 1) hk2_hi; omega) ?_ ?_
      · intro i hi1 hik
        have hiter : f^[i] v = f^[i - 1] y := by
          conv_lhs => rw [show i = (i - 1) + 1 by omega]
          rw [Function.iterate_succ_apply, hfv]
        rw [hiter, hdown_sim (i - 1) (by omega)]; exact (hs_R (i - 1) (by omega)).2
      · have hiter : f^[0 + 1 + s] v = f^[s] y := by
          rw [Nat.zero_add, Nat.add_comm, Function.iterate_succ_apply, hfv]
        rw [hiter, hdown_sim s le_rfl]; exact hs_dp
    · obtain ⟨z', hz'_filt, hz_eq⟩ := Finset.mem_image.mp hz_img
      rw [← hz_eq]
      have hreach : ∃ t : ℕ, ((sumStep p₂)^[t] (Sum.inl z')).isRight = true :=
        ⟨h₂, (Finset.mem_filter.mp hz'_filt).2⟩
      let t₂ := Nat.find hreach
      have ht₂_le : t₂ ≤ h₂ := Nat.find_min' hreach (Finset.mem_filter.mp hz'_filt).2
      have hnot : ∀ i < t₂, ((sumStep p₂)^[i] (Sum.inl z')).isRight = false :=
        fun i hi => Bool.eq_false_iff.mpr (Nat.find_min hreach hi)
      obtain ⟨hend, hmem⟩ := hsim2 z' t₂ hnot
      have hfz_v : f^[t₂] z'.1 = v := by
        rw [hend]
        cases hzz : (sumStep p₂)^[t₂] (Sum.inl z') with
        | inl _ => have hsp := Nat.find_spec hreach; rw [hzz] at hsp; simp at hsp
        | inr r => cases r; rfl
      refine ⟨t₂, ht₂_le, hfz_v, ?_⟩
      refine trailLen_eq_of_first_dp_ow (by omega) (by have := hh_bound (S₂'.card + 1) hk2_hi; omega) ?_ ?_
      · intro i hi1 hik
        by_cases hit : i < t₂
        · exact hS₂'_ndp _ (hmem i hit)
        · by_cases hieq : i = t₂
          · rw [hieq, hfz_v]; exact hv
          · have hiter : f^[i] z'.1 = f^[i - t₂ - 1] y := by
              conv_lhs => rw [show i = (i - t₂ - 1) + 1 + t₂ by omega]
              rw [Function.iterate_add_apply, hfz_v, Function.iterate_succ_apply, hfv]
            rw [hiter, hdown_sim (i - t₂ - 1) (by omega)]; exact (hs_R (i - t₂ - 1) (by omega)).2
      · have hiter : f^[t₂ + 1 + s] z'.1 = f^[s] y := by
          rw [show t₂ + 1 + s = (s + 1) + t₂ by omega, Function.iterate_add_apply, hfz_v,
            Function.iterate_succ_apply, hfv]
        rw [hiter, hdown_sim s le_rfl]; exact hs_dp
  obtain ⟨t₁, _, hfx_u, hlen1⟩ := hreach1
  obtain ⟨t₂, _, hfz_v, hlen2⟩ := hreach2
  have hdp1 : f^[trailLen d f L x] x = dstar := by
    rw [hlen1, show t₁ + 1 + s = (s + 1) + t₁ by omega, Function.iterate_add_apply, hfx_u,
      Function.iterate_succ_apply, hfu, hdown_sim s le_rfl]
  have hdp2 : f^[trailLen d f L z] z = dstar := by
    rw [hlen2, show t₂ + 1 + s = (s + 1) + t₂ by omega, Function.iterate_add_apply, hfz_v,
      Function.iterate_succ_apply, hfv, hdown_sim s le_rfl]
  exact ⟨⟨⟨hL1, by rw [hdp1]; exact hs_dp⟩, ⟨hL1, by rw [hdp2]; exact hs_dp⟩,
    hdp1.trans hdp2.symm, huv, hfu.trans hfv.symm, ⟨t₁, by omega, hfx_u⟩, ⟨t₂, by omega, hfz_v⟩⟩,
    hdp1, hdp2⟩

/-- **Theorem 9(i), conjunct 1.** Finite-`N` lower bound on `pGoldOW` for literal direct-mapped
Always-Overwrite vOW 1999. -/
theorem ow_pGold_lower_bound {N d L w K : ℕ}
    (hw : 1 ≤ w) (hK : 2 ≤ K) (hd_lo : 8 * N ≤ d ^ 2) (hd_hi : 4 * d ≤ N) (hL : 6 * N ≤ d * L)
    (u v : Fin N) (huv : u ≠ v) (hu : d ≤ u.val) (hv : d ≤ v.val) :
    let Fcol := Finset.univ.filter (fun f : Fin N → Fin N => f u = f v)
    let pGoldOW : ℝ :=
      ((Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin K → Fin N) =>
        p.1 u = p.1 v ∧ owDetects (d := d) (L := L) (w := w) p.1 p.2 u v)).card : ℝ) / ((Fcol.card : ℝ) * (N : ℝ) ^ K)
    (1 / 8192 : ℝ) * ((d : ℝ) / (N : ℝ)) ^ 2 *
      ((K : ℝ) * ((K : ℝ) - 1) * ((N : ℝ) / (8 * (d : ℝ) ^ 2)) ^ 2 /
        (1 + (K : ℝ) * (2 / (w : ℝ) + 20 * (N : ℝ) / (d : ℝ) ^ 2)) ^ 2) ≤ pGoldOW := by
  intro Fcol pGoldOW
  have hN2 : 2 ≤ N := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩ |>.trans_eq (Fintype.card_fin N)
  have hd1 : 1 ≤ d := by nlinarith
  have hd32 : 32 ≤ d := by nlinarith
  have hN128 : 128 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  set M := N - d
  set A : Finset (Fin N) := ((nonDPSet N d).erase u).erase v
  let D : Finset (Fin N) := dpSet N d
  have hu_nonDP : u ∈ nonDPSet N d := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
  have hv_nonDP : v ∈ nonDPSet N d := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
  have hv_erase : v ∈ (nonDPSet N d).erase u := Finset.mem_erase.mpr ⟨huv.symm, hv_nonDP⟩
  have huA : u ∉ A := fun h => Finset.notMem_erase u (nonDPSet N d) (Finset.mem_of_mem_erase h)
  have hvA : v ∉ A := Finset.notMem_erase v ((nonDPSet N d).erase u)
  have huD : u ∉ D := by simp [D, dpSet]; omega
  have hAcard : A.card = M - 2 := by
    rw [Finset.card_erase_of_mem hv_erase, Finset.card_erase_of_mem hu_nonDP, card_nonDPSet (by omega)]
    omega
  obtain ⟨ha4, _, h2b_N8, h2b_M, hwin_sum⟩ := jointTreeProb_window_sum_lower_bound hN2 hd_lo hd_hi
  set a : ℕ := Nat.ceil ((N : ℝ) ^ 2 / (4 * (d : ℝ) ^ 2))
  set b : ℕ := Nat.floor ((N : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2))
  let GoodFcol := goodFcolOW N d L w u v
  -- Step 1: Every `f ∈ GoodFcol` yields the per-function `owDetects` lower bound.
  have hper_good_f : ∀ f ∈ GoodFcol,
      ((K : ℝ) * ((K : ℝ) - 1) * ((N : ℝ) / (8 * (d : ℝ) ^ 2)) ^ 2 /
        (1 + (K : ℝ) * (2 / (w : ℝ) + 20 * (N : ℝ) / (d : ℝ) ^ 2)) ^ 2) * (N : ℝ) ^ K ≤
      ((Finset.univ.filter (fun x₀ : Fin K → Fin N =>
        owDetects (d := d) (L := L) (w := w) f x₀ u v)).card : ℝ) := by
    intro f hf
    obtain ⟨dstar, T₁, T₂, S_all, h1, h2, h3, h4, h5, h6, h7, h8⟩ := (Finset.mem_filter.mp hf).2
    exact ow_given_good_f_lower_bound hw hK hd1 (by omega) h1 h2 h3 h4 h5 h6 h7 h8
  -- Step 2: Lower bound `GoodFcol.card / Fcol.card ≥ (1 / 2048) * (d / N)^2` via injection.
  let PairIdx : Finset (Σ _ : Finset (Fin N), Finset (Fin N)) :=
    (Finset.Icc a b).biUnion (fun k₁ =>
      (Finset.Icc a b).biUnion (fun k₂ =>
        (A.powersetCard (k₁ - 1)).sigma (fun S₁' => (A \ S₁').powersetCard (k₂ - 1))))
  have hPairIdx_mem : ∀ idx ∈ PairIdx,
      idx.1 ⊆ A ∧ idx.2 ⊆ A ∧ Disjoint idx.1 idx.2 ∧
      a ≤ idx.1.card + 1 ∧ idx.1.card + 1 ≤ b ∧ a ≤ idx.2.card + 1 ∧ idx.2.card + 1 ≤ b := by
    intro ⟨S₁', S₂'⟩ hidx
    obtain ⟨k₁, hk₁, hrest⟩ := Finset.mem_biUnion.mp hidx
    obtain ⟨k₂, hk₂, hsig⟩ := Finset.mem_biUnion.mp hrest
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hsig
    obtain ⟨hS₁'sub, hS₁'card⟩ := Finset.mem_powersetCard.mp h1
    obtain ⟨hS₂'sub, hS₂'card⟩ := Finset.mem_powersetCard.mp h2
    have hk₁' := Finset.mem_Icc.mp hk₁
    have hk₂' := Finset.mem_Icc.mp hk₂
    have hdisj' : Disjoint S₁' S₂' := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_sdiff.mp (hS₂'sub hx2)).2 hx1
    exact ⟨hS₁'sub, hS₂'sub.trans Finset.sdiff_subset, hdisj',
      by omega, by omega, by omega, by omega⟩
  let Domain := PairIdx.sigma (fun idx => goodFiberOW N d w u v idx.1 idx.2)
  have hDom_le_Good : Domain.card ≤ GoodFcol.card := by
    let phi : ↥Domain → ↥GoodFcol := fun ⟨⟨⟨S₁', S₂'⟩, tup⟩, hmem⟩ =>
      have hp := hPairIdx_mem ⟨S₁', S₂'⟩ (Finset.mem_sigma.mp hmem).1
      ⟨buildFOW N d u v S₁' S₂' tup.1 tup.2.1 tup.2.2.1.1 tup.2.2.1.2 tup.2.2.2,
        (buildFOW_props hw hd_lo hd_hi hL huv hu hv S₁' S₂' hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
          hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2 tup.1 tup.2.1 tup.2.2.1.1 tup.2.2.1.2 tup.2.2.2
          (Finset.mem_sigma.mp hmem).2).1⟩
    have hphi_inj : Function.Injective phi := by
      intro ⟨⟨⟨S₁', S₂'⟩, tup₁⟩, hmem₁⟩ ⟨⟨⟨T₁', T₂'⟩, tup₂⟩, hmem₂⟩ heq
      have hp₁ := hPairIdx_mem ⟨S₁', S₂'⟩ (Finset.mem_sigma.mp hmem₁).1
      have hp₂ := hPairIdx_mem ⟨T₁', T₂'⟩ (Finset.mem_sigma.mp hmem₂).1
      dsimp only at hp₁ hp₂
      have hb₁ := buildFOW_props hw hd_lo hd_hi hL huv hu hv S₁' S₂' hp₁.1 hp₁.2.1 hp₁.2.2.1
        hp₁.2.2.2.1 hp₁.2.2.2.2.1 hp₁.2.2.2.2.2.1 hp₁.2.2.2.2.2.2
        tup₁.1 tup₁.2.1 tup₁.2.2.1.1 tup₁.2.2.1.2 tup₁.2.2.2 (Finset.mem_sigma.mp hmem₁).2
      have hb₂ := buildFOW_props hw hd_lo hd_hi hL huv hu hv T₁' T₂' hp₂.1 hp₂.2.1 hp₂.2.2.1
        hp₂.2.2.2.1 hp₂.2.2.2.2.1 hp₂.2.2.2.2.2.1 hp₂.2.2.2.2.2.2
        tup₂.1 tup₂.2.1 tup₂.2.2.1.1 tup₂.2.2.1.2 tup₂.2.2.2 (Finset.mem_sigma.mp hmem₂).2
      have hf_eq : buildFOW N d u v S₁' S₂' tup₁.1 tup₁.2.1 tup₁.2.2.1.1 tup₁.2.2.1.2 tup₁.2.2.2 =
          buildFOW N d u v T₁' T₂' tup₂.1 tup₂.2.1 tup₂.2.2.1.1 tup₂.2.2.1.2 tup₂.2.2.2 :=
        congrArg Subtype.val heq
      have hS1_eq : S₁' = T₁' := by
        have h1 : insert u S₁' = insert u T₁' :=
          hb₁.2.1.symm.trans ((congrArg (fun f => branchAnc d f u v) hf_eq).trans hb₂.2.1)
        rw [← Finset.erase_insert (fun h => huA (hp₁.1 h)), h1,
          Finset.erase_insert (fun h => huA (hp₂.1 h))]
      have hS2_eq : S₂' = T₂' := by
        have h2 : insert v S₂' = insert v T₂' :=
          hb₁.2.2.symm.trans ((congrArg (fun f => branchAnc d f v u) hf_eq).trans hb₂.2.2)
        rw [← Finset.erase_insert (fun h => hvA (hp₁.2.1 h)), h2,
          Finset.erase_insert (fun h => hvA (hp₂.2.1 h))]
      subst hS1_eq; subst hS2_eq
      rcases tup₁ with ⟨p₁a, p₂a, ⟨qa, ya⟩, hDa⟩
      rcases tup₂ with ⟨p₁b, p₂b, ⟨qb, yb⟩, hDb⟩
      have huS₁' : u ∉ S₁' := fun h => huA (hp₁.1 h)
      have hvS₂' : v ∉ S₂' := fun h => hvA (hp₁.2.1 h)
      have hp1_eq : p₁a = p₁b := by
        funext x; have hval := congrFun hf_eq x.1
        simp only [buildFOW, x.2, ↓reduceDIte] at hval
        cases h1 : p₁a x with
        | inl w1 =>
          cases h2 : p₁b x with
          | inl w2 => rw [h1, h2] at hval; exact congrArg Sum.inl (Subtype.ext hval)
          | inr r2 =>
            cases r2; rw [h1, h2] at hval; simp only [treeValOW] at hval
            exact absurd (hval ▸ w1.2) huS₁'
        | inr r1 =>
          cases h2 : p₁b x with
          | inl w2 =>
            cases r1; rw [h1, h2] at hval; simp only [treeValOW] at hval
            exact absurd (hval.symm ▸ w2.2) huS₁'
          | inr r2 => cases r1; cases r2; rfl
      have hp2_eq : p₂a = p₂b := by
        funext x
        have hxn1 : x.1 ∉ S₁' := fun h => Finset.disjoint_left.mp hp₁.2.2.1 h x.2
        have hval := congrFun hf_eq x.1
        simp only [buildFOW, hxn1, x.2, ↓reduceDIte] at hval
        cases h1 : p₂a x with
        | inl w1 =>
          cases h2 : p₂b x with
          | inl w2 => rw [h1, h2] at hval; exact congrArg Sum.inl (Subtype.ext hval)
          | inr r2 =>
            cases r2; rw [h1, h2] at hval; simp only [treeValOW] at hval
            exact absurd (hval ▸ w1.2) hvS₂'
        | inr r1 =>
          cases h2 : p₂b x with
          | inl w2 =>
            cases r1; rw [h1, h2] at hval; simp only [treeValOW] at hval
            exact absurd (hval.symm ▸ w2.2) hvS₂'
          | inr r2 => cases r1; cases r2; rfl
      have hq_eq : qa = qb := by
        funext x
        have hxn1 : x.1 ∉ S₁' := fun h => (Finset.mem_sdiff.mp x.2).2 (Finset.mem_union_left _ (Finset.mem_insert_of_mem h))
        have hxn2 : x.1 ∉ S₂' := fun h => (Finset.mem_sdiff.mp x.2).2 (Finset.mem_union_right _ (Finset.mem_insert_of_mem h))
        have hval := congrFun hf_eq x.1
        simp only [buildFOW, hxn1, hxn2, x.2, ↓reduceDIte] at hval
        exact Subtype.ext hval
      have hy_eq : ya = yb := by
        have huS₂' : u ∉ S₂' := fun h => huA (hp₁.2.1 h)
        have huR : u ∉ nonDPSet N d \ (insert u S₁' ∪ insert v S₂') :=
          fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_insert_self u S₁'))
        have hval := congrFun hf_eq u
        simp only [buildFOW, huS₁', huS₂', huR, huD, D, ↓reduceDIte] at hval
        exact hval
      have hhD_eq : hDa = hDb := by
        funext x
        have hxd : x.1.val < d := (Finset.mem_filter.mp x.2).2
        have hxn1 : x.1 ∉ S₁' := fun h => by
          have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hp₁.1 h)))).2; omega
        have hxn2 : x.1 ∉ S₂' := fun h => by
          have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hp₁.2.1 h)))).2; omega
        have hxnR : x.1 ∉ nonDPSet N d \ (insert u S₁' ∪ insert v S₂') := fun h => by
          have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2; omega
        have hval := congrFun hf_eq x.1
        simp only [buildFOW, hxn1, hxn2, hxnR, x.2, ↓reduceDIte] at hval
        exact hval
      subst hp1_eq; subst hp2_eq; subst hq_eq; subst hy_eq; subst hhD_eq
      rfl
    have hc := Fintype.card_le_of_injective phi hphi_inj
    rwa [Fintype.card_coe, Fintype.card_coe] at hc
  -- Lower bound `GoodFcol.card / Fcol.card ≥ (1 / 2048) * (d / N)^2`.
  have hFcol_pos : (0 : ℝ) < (Fcol.card : ℝ) := by rw [card_Fcol_eq huv]; positivity
  have hGood_prob : (1 / 8192 : ℝ) * ((d : ℝ) / (N : ℝ)) ^ 2 ≤ (GoodFcol.card : ℝ) / (Fcol.card : ℝ) := by
    have hfiber_ge : ∀ idx ∈ PairIdx,
        let k₁ := idx.1.card + 1
        let k₂ := idx.2.card + 1
        (1 / 16 : ℝ) * ((k₁ : ℝ) ^ (k₁ - 2) * (k₂ : ℝ) ^ (k₂ - 2) *
            ((N - k₁ - k₂ : ℕ) : ℝ) ^ (M - k₁ - k₂) * (N : ℝ) ^ (d + 1)) ≤
          ((goodFiberOW N d w u v idx.1 idx.2).card : ℝ) := by
      intro ⟨S₁', S₂'⟩ hidx k₁ k₂
      have hp := hPairIdx_mem ⟨S₁', S₂'⟩ hidx
      have huS₁' : u ∉ S₁' := fun h => huA (hp.1 h)
      have hvS₂' : v ∉ S₂' := fun h => hvA (hp.2.1 h)
      have hdisjS : Disjoint (insert u S₁') (insert v S₂') := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases Finset.mem_insert.mp hx1 with rfl | hx1'
        · rcases Finset.mem_insert.mp hx2 with h | hx2'
          · exact huv h
          · exact huA (hp.2.1 hx2')
        · rcases Finset.mem_insert.mp hx2 with rfl | hx2'
          · exact hvA (hp.1 hx1')
          · exact Finset.disjoint_left.mp hp.2.2.1 hx1' hx2'
      have hS1_sub : insert u S₁' ⊆ nonDPSet N d := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hu_nonDP
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hp.1 hx'))
      have hS2_sub : insert v S₂' ⊆ nonDPSet N d := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hv_nonDP
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hp.2.1 hx'))
      have hS1_card : (insert u S₁').card = k₁ := Finset.card_insert_of_notMem huS₁'
      have hS2_card : (insert v S₂').card = k₂ := Finset.card_insert_of_notMem hvS₂'
      have hsh1 := shallow_tree_markov_half (V := ↥S₁')
      have hsh2 := shallow_tree_markov_half (V := ↥S₂')
      rw [Fintype.card_coe] at hsh1 hsh2
      have hF1 : (Finset.univ.filter (isSumForest (V := ↥S₁') (R := Unit))).card = k₁ ^ (k₁ - 2) := by
        have h1 := (card_isSumForest_eq_of_card_eq (V₁ := ↥S₁') (R₁ := Unit) (V₂ := Fin S₁'.card) (R₂ := Fin 1)
          (by simp) (by simp)).trans (card_isSumForest_eq_abelTerm S₁'.card 1)
        have h2 : abelTerm S₁'.card 1 = k₁ ^ (k₁ - 2) := by
          have := abelTerm_one_eq k₁ (by dsimp only [k₁]; omega)
          simpa [show k₁ - 1 = S₁'.card by dsimp only [k₁]; omega] using this
        exact h1.trans h2
      have hF2 : (Finset.univ.filter (isSumForest (V := ↥S₂') (R := Unit))).card = k₂ ^ (k₂ - 2) := by
        have h1 := (card_isSumForest_eq_of_card_eq (V₁ := ↥S₂') (R₁ := Unit) (V₂ := Fin S₂'.card) (R₂ := Fin 1)
          (by simp) (by simp)).trans (card_isSumForest_eq_abelTerm S₂'.card 1)
        have h2 : abelTerm S₂'.card 1 = k₂ ^ (k₂ - 2) := by
          have := abelTerm_one_eq k₂ (by dsimp only [k₂]; omega)
          simpa [show k₂ - 1 = S₂'.card by dsimp only [k₂]; omega] using this
        exact h1.trans h2
      rw [hF1, Nat.cast_pow] at hsh1
      rw [hF2, Nat.cast_pow] at hsh2
      have hk_ub : (((insert u S₁').card + (insert v S₂').card : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 / (d : ℝ) ^ 2 := by
        rw [hS1_card, hS2_card]
        have hb_le : (b : ℝ) ≤ (N : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2) := Nat.floor_le (by positivity)
        have hk1_r : (k₁ : ℝ) ≤ (b : ℝ) := by exact_mod_cast hp.2.2.2.2.1
        have hk2_r : (k₂ : ℝ) ≤ (b : ℝ) := by exact_mod_cast hp.2.2.2.2.2.2
        push_cast; linarith [show 2 * ((N : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2)) = (N : ℝ) ^ 2 / (d : ℝ) ^ 2 by ring]
      have hdown := downstream_and_slot_good_quarter hw hd_lo hd_hi hN2 hS1_sub hS2_sub hdisjS
        (by rw [hS1_card, hS2_card]; omega) hk_ub
      have hU_c : (Finset.univ \ (insert u S₁' ∪ insert v S₂')).card = N - k₁ - k₂ := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_union_of_disjoint hdisjS, hS1_card, hS2_card, Nat.sub_add_eq]
      have hR_c : (nonDPSet N d \ (insert u S₁' ∪ insert v S₂')).card = M - k₁ - k₂ := by
        rw [Finset.card_sdiff_of_subset (Finset.union_subset hS1_sub hS2_sub), card_nonDPSet (by omega),
          Finset.card_union_of_disjoint hdisjS, hS1_card, hS2_card, Nat.sub_add_eq]
      dsimp only at hdown
      rw [hU_c, hR_c] at hdown
      dsimp only [goodFiberOW]
      rw [Finset.card_product, Finset.card_product, Nat.cast_mul, Nat.cast_mul]
      have h12 := mul_le_mul hsh1 hsh2
        (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by norm_num)) (Nat.cast_nonneg _)
      have h123 := mul_le_mul h12 hdown
        (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      calc (1 / 16 : ℝ) * ((k₁ : ℝ) ^ (k₁ - 2) * (k₂ : ℝ) ^ (k₂ - 2) *
              ((N - k₁ - k₂ : ℕ) : ℝ) ^ (M - k₁ - k₂) * (N : ℝ) ^ (d + 1))
          = (k₁ : ℝ) ^ (k₁ - 2) / 2 * ((k₂ : ℝ) ^ (k₂ - 2) / 2) *
              ((1 / 4 : ℝ) * (((N - k₁ - k₂ : ℕ) : ℝ) ^ (M - k₁ - k₂) * (N : ℝ) ^ (d + 1))) := by ring
        _ ≤ _ := h123
        _ = _ := by ring
    have hDomain_ge :
        (1 / 16 : ℝ) * (Fcol.card : ℝ) *
          ∑ k₁ ∈ Finset.Icc a b, ∑ k₂ ∈ Finset.Icc a b, jointTreeProb N d k₁ k₂ ≤
        (Domain.card : ℝ) := by
      have hDom_sum : (Domain.card : ℝ) = ∑ idx ∈ PairIdx, ((goodFiberOW N d w u v idx.1 idx.2).card : ℝ) := by
        dsimp only [Domain]; rw [Finset.card_sigma, Nat.cast_sum]
      rw [hDom_sum]
      have hdisj1 : Set.PairwiseDisjoint (Finset.Icc a b : Set ℕ) (fun k₁ =>
          (Finset.Icc a b).biUnion (fun k₂ =>
            (A.powersetCard (k₁ - 1)).sigma (fun S₁' => (A \ S₁').powersetCard (k₂ - 1)))) := by
        intro x₁ hx₁ x₂ hx₂ hne; show Disjoint _ _; rw [Finset.disjoint_left]
        intro idx h1 h2
        obtain ⟨_, _, h1s⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨_, _, h2s⟩ := Finset.mem_biUnion.mp h2
        have hc1 := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp h1s).1).2
        have hc2 := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp h2s).1).2
        have hx₁' := Finset.mem_Icc.mp hx₁; have hx₂' := Finset.mem_Icc.mp hx₂
        exact hne (by omega)
      have hdisj2 : ∀ k₁ ∈ Finset.Icc a b, Set.PairwiseDisjoint (Finset.Icc a b : Set ℕ) (fun k₂ =>
          (A.powersetCard (k₁ - 1)).sigma (fun S₁' => (A \ S₁').powersetCard (k₂ - 1))) := by
        intro k₁ _ y₁ hy₁ y₂ hy₂ hne; show Disjoint _ _; rw [Finset.disjoint_left]
        intro idx h1 h2
        have hc1 := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp h1).2).2
        have hc2 := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp h2).2).2
        have hy₁' := Finset.mem_Icc.mp hy₁; have hy₂' := Finset.mem_Icc.mp hy₂
        exact hne (by omega)
      have hsum_split :
          ∑ idx ∈ PairIdx, ((goodFiberOW N d w u v idx.1 idx.2).card : ℝ) =
            ∑ k₁ ∈ Finset.Icc a b, ∑ k₂ ∈ Finset.Icc a b,
              ∑ idx ∈ (A.powersetCard (k₁ - 1)).sigma (fun S₁' => (A \ S₁').powersetCard (k₂ - 1)),
                ((goodFiberOW N d w u v idx.1 idx.2).card : ℝ) := by
        dsimp only [PairIdx]; rw [Finset.sum_biUnion hdisj1]
        exact Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_biUnion (hdisj2 k₁ hk₁)
      rw [hsum_split, Finset.mul_sum]
      refine Finset.sum_le_sum fun k₁ hk₁ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k₂ hk₂ => ?_
      have hk₁' := Finset.mem_Icc.mp hk₁; have hk₂' := Finset.mem_Icc.mp hk₂
      let P12 := (A.powersetCard (k₁ - 1)).sigma (fun S₁' => (A \ S₁').powersetCard (k₂ - 1))
      have hP12_card : P12.card = (M - 2).choose (k₁ - 1) * (M - 1 - k₁).choose (k₂ - 1) := by
        dsimp only [P12]; rw [Finset.card_sigma]
        have hinner : ∀ S₁' ∈ A.powersetCard (k₁ - 1),
            ((A \ S₁').powersetCard (k₂ - 1)).card = (M - 1 - k₁).choose (k₂ - 1) := by
          intro S₁' hS₁'
          obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS₁'
          rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hsub, hAcard, hcard]
          congr 1; omega
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard, hAcard, smul_eq_mul]
      have hinner_ge :
          (P12.card : ℝ) *
            ((1 / 16 : ℝ) * ((k₁ : ℝ) ^ (k₁ - 2) * (k₂ : ℝ) ^ (k₂ - 2) *
              ((N - k₁ - k₂ : ℕ) : ℝ) ^ (M - k₁ - k₂) * (N : ℝ) ^ (d + 1))) ≤
          ∑ idx ∈ P12, ((goodFiberOW N d w u v idx.1 idx.2).card : ℝ) := by
        calc (P12.card : ℝ) * _
            = ∑ _idx ∈ P12, ((1 / 16 : ℝ) * ((k₁ : ℝ) ^ (k₁ - 2) * (k₂ : ℝ) ^ (k₂ - 2) *
                ((N - k₁ - k₂ : ℕ) : ℝ) ^ (M - k₁ - k₂) * (N : ℝ) ^ (d + 1))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ idx ∈ P12, ((goodFiberOW N d w u v idx.1 idx.2).card : ℝ) := by
              refine Finset.sum_le_sum fun idx hidx => ?_
              have hmemP : idx ∈ PairIdx := Finset.mem_biUnion.mpr ⟨k₁, hk₁,
                Finset.mem_biUnion.mpr ⟨k₂, hk₂, hidx⟩⟩
              have hc1 : idx.1.card + 1 = k₁ := by
                have := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hidx).1).2; omega
              have hc2 : idx.2.card + 1 = k₂ := by
                have := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hidx).2).2; omega
              have hfg := hfiber_ge idx hmemP
              dsimp only at hfg; rwa [hc1, hc2] at hfg
      refine le_trans ?_ hinner_ge
      rw [hP12_card, card_Fcol_eq huv, Nat.cast_pow]
      unfold jointTreeProb; push_cast
      have hpow_F : (N : ℝ) ^ (N - 1) = (N : ℝ) ^ (M - 2) * (N : ℝ) ^ (d + 1) := by
        rw [← pow_add]; congr 1; omega
      have hNpow_ne : (N : ℝ) ^ (M - 2) ≠ 0 := by positivity
      rw [hpow_F]; field_simp [hNpow_ne]
      exact le_of_eq (by dsimp only [M]; ring)
    have hDom_le_r : (Domain.card : ℝ) ≤ (GoodFcol.card : ℝ) := by exact_mod_cast hDom_le_Good
    have h1 : (1 / 16 : ℝ) * ((1 / 128 : ℝ) * ((d : ℝ) / (N : ℝ)) ^ 2) ≤
        (1 / 16 : ℝ) * ∑ k₁ ∈ Finset.Icc a b, ∑ k₂ ∈ Finset.Icc a b, jointTreeProb N d k₁ k₂ :=
      mul_le_mul_of_nonneg_left hwin_sum (by norm_num)
    have h2 : (1 / 16 : ℝ) * ∑ k₁ ∈ Finset.Icc a b, ∑ k₂ ∈ Finset.Icc a b, jointTreeProb N d k₁ k₂ ≤
        (GoodFcol.card : ℝ) / (Fcol.card : ℝ) := by
      rw [le_div_iff₀ hFcol_pos]; linarith
    have hnn : 0 ≤ ((d : ℝ) / (N : ℝ)) ^ 2 := by positivity
    linarith
  -- Step 3: Combine `hGood_prob` with `hper_good_f`.
  have hcard_total :
      (Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin K → Fin N) =>
        p.1 u = p.1 v ∧ owDetects (d := d) (L := L) (w := w) p.1 p.2 u v)).card =
      ∑ f ∈ Fcol, (Finset.univ.filter (fun x₀ : Fin K → Fin N =>
        owDetects (d := d) (L := L) (w := w) f x₀ u v)).card := by
    rw [Finset.card_filter]
    have hprod : (Finset.univ : Finset ((Fin N → Fin N) × (Fin K → Fin N))) =
        Finset.univ ×ˢ Finset.univ := Finset.univ_product_univ.symm
    rw [hprod, Finset.sum_product, Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : f u = f v
    · rw [Finset.card_filter]; simp only [hf, true_and, ↓reduceIte]
    · simp only [hf, false_and, ↓reduceIte, Finset.sum_const_zero]
  set factor : ℝ := (K : ℝ) * ((K : ℝ) - 1) * ((N : ℝ) / (8 * (d : ℝ) ^ 2)) ^ 2 /
    (1 + (K : ℝ) * (2 / (w : ℝ) + 20 * (N : ℝ) / (d : ℝ) ^ 2)) ^ 2
  have hGood_sub : GoodFcol ⊆ Fcol := Finset.filter_subset _ _
  have hnum_ge : (GoodFcol.card : ℝ) * (factor * (N : ℝ) ^ K) ≤
      ((Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin K → Fin N) =>
        p.1 u = p.1 v ∧ owDetects (d := d) (L := L) (w := w) p.1 p.2 u v)).card : ℝ) := by
    rw [hcard_total, Nat.cast_sum]
    calc (GoodFcol.card : ℝ) * (factor * (N : ℝ) ^ K)
        = ∑ _f ∈ GoodFcol, (factor * (N : ℝ) ^ K) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ GoodFcol, ((Finset.univ.filter (fun x₀ : Fin K → Fin N =>
            owDetects (d := d) (L := L) (w := w) f x₀ u v)).card : ℝ) :=
          Finset.sum_le_sum hper_good_f
      _ ≤ ∑ f ∈ Fcol, ((Finset.univ.filter (fun x₀ : Fin K → Fin N =>
            owDetects (d := d) (L := L) (w := w) f x₀ u v)).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hGood_sub (fun _ _ _ => Nat.cast_nonneg _)
  have hNK_pos : (0 : ℝ) < (N : ℝ) ^ K := by positivity
  have hpGold_ge : ((GoodFcol.card : ℝ) / (Fcol.card : ℝ)) * factor ≤ pGoldOW := by
    dsimp only [pGoldOW]
    have hdiv := div_le_div_of_nonneg_right hnum_ge (mul_nonneg hFcol_pos.le hNK_pos.le)
    refine le_trans (le_of_eq ?_) hdiv
    rw [← mul_assoc (GoodFcol.card : ℝ), mul_div_mul_right _ _ hNK_pos.ne', mul_div_right_comm]
  have hfac_nn : 0 ≤ factor := by
    dsimp only [factor]
    have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have : 0 ≤ (K : ℝ) * ((K : ℝ) - 1) := by nlinarith
    positivity
  exact le_trans (mul_le_mul_of_nonneg_right hGood_prob hfac_nn) hpGold_ge

/-- **Theorem 9(i), conjunct 3.** Finite-`N` `O(N^{3/2} / √w)` upper bound on `expWork / pGoldOW`. -/
theorem ow_expWork_div_pGold_le {N d L w K : ℕ}
    (hd_lo : 8 * N ≤ d ^ 2) (_hd_hi : 4 * d ≤ N) (hN2 : 2 ≤ N)
    {pGoldOW expWork : ℝ}
    (hpGold :
      (1 / 8192 : ℝ) * ((d : ℝ) / (N : ℝ)) ^ 2 *
        ((K : ℝ) * ((K : ℝ) - 1) * ((N : ℝ) / (8 * (d : ℝ) ^ 2)) ^ 2 /
          (1 + (K : ℝ) * (2 / (w : ℝ) + 20 * (N : ℝ) / (d : ℝ) ^ 2)) ^ 2) ≤ pGoldOW)
    (hexpWork : expWork ≤ (K : ℝ) * ((N : ℝ) / (d : ℝ)) * (1 + 2 * (L : ℝ) / (d : ℝ)))
    (hw2 : 2 ≤ w) (hK_lo : w ≤ K) (hK_hi : K ≤ 12 * w)
    (hd_wlo : w * N ≤ d ^ 2) (hd_whi : d ^ 2 ≤ 16 * w * N) (hL_hi : d * L ≤ 24 * N) :
    expWork / pGoldOW ≤ (10 ^ 11 : ℝ) * (N : ℝ) * Real.sqrt (N : ℝ) / Real.sqrt (w : ℝ) := by
  have hd1 : 1 ≤ d := by nlinarith
  have hK2 : 2 ≤ K := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  have hwpos : (0 : ℝ) < (w : ℝ) := by positivity
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK2_r : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
  have hKK1_pos : 0 < (K : ℝ) * ((K : ℝ) - 1) := by nlinarith
  set lb : ℝ := (1 / 8192 : ℝ) * ((d : ℝ) / (N : ℝ)) ^ 2 *
    ((K : ℝ) * ((K : ℝ) - 1) * ((N : ℝ) / (8 * (d : ℝ) ^ 2)) ^ 2 /
      (1 + (K : ℝ) * (2 / (w : ℝ) + 20 * (N : ℝ) / (d : ℝ) ^ 2)) ^ 2)
  have hlb_pos : 0 < lb := by dsimp only [lb]; positivity
  have hp_pos : 0 < pGoldOW := lt_of_lt_of_le hlb_pos hpGold
  set t : ℝ := (d : ℝ) ^ 2 / ((w : ℝ) * (N : ℝ))
  set k : ℝ := (K : ℝ) / (w : ℝ)
  have ht_lo : 1 ≤ t := by dsimp only [t]; rw [one_le_div (by positivity)]; exact_mod_cast hd_wlo
  have ht_hi : t ≤ 16 := by
    dsimp only [t]; rw [div_le_iff₀ (by positivity)]
    have : (d : ℝ) ^ 2 ≤ 16 * (w : ℝ) * (N : ℝ) := by exact_mod_cast hd_whi
    linarith
  have hk_lo : 1 ≤ k := by dsimp only [k]; rw [one_le_div hwpos]; exact_mod_cast hK_lo
  have hk_hi : k ≤ 12 := by dsimp only [k]; rw [div_le_iff₀ hwpos]; exact_mod_cast hK_hi
  have h1_2L : 1 + 2 * (L : ℝ) / (d : ℝ) ≤ 7 := by
    have h1 : (d : ℝ) * (L : ℝ) ≤ 24 * (N : ℝ) := by exact_mod_cast hL_hi
    have h2 : 8 * (N : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast hd_lo
    have h3 : (L : ℝ) / (d : ℝ) ≤ 3 := by rw [div_le_iff₀ hdpos]; nlinarith
    rw [mul_div_assoc]; linarith
  have hexp_le : expWork ≤ 7 * (K : ℝ) * ((N : ℝ) / (d : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left h1_2L (show (0 : ℝ) ≤ (K : ℝ) * ((N : ℝ) / (d : ℝ)) by positivity)
    linarith
  have hdiv_le : expWork / pGoldOW ≤ (7 * (K : ℝ) * ((N : ℝ) / (d : ℝ))) / lb :=
    le_trans (div_le_div_of_nonneg_right hexp_le hp_pos.le)
      (div_le_div_of_nonneg_left (by positivity) hlb_pos hpGold)
  refine le_trans hdiv_le ?_
  have hden_le : 1 + (K : ℝ) * (2 / (w : ℝ) + 20 * (N : ℝ) / (d : ℝ) ^ 2) ≤ k * (3 + 20 / t) := by
    have hrew : (K : ℝ) * (2 / (w : ℝ) + 20 * (N : ℝ) / (d : ℝ) ^ 2) = k * (2 + 20 / t) := by
      dsimp only [k, t]; field_simp [hwpos.ne', hNpos.ne', hdpos.ne']
    rw [hrew]; nlinarith
  have hKK1_ge : (1 / 2 : ℝ) * (K : ℝ) ^ 2 ≤ (K : ℝ) * ((K : ℝ) - 1) := by nlinarith
  have hd_eq : (d : ℝ) = Real.sqrt t * (Real.sqrt (w : ℝ) * Real.sqrt (N : ℝ)) := by
    have hsq : (d : ℝ) ^ 2 = t * ((w : ℝ) * (N : ℝ)) := by
      dsimp only [t]; field_simp [hwpos.ne', hNpos.ne']
    rw [← Real.sqrt_sq hdpos.le, hsq, Real.sqrt_mul (by linarith), Real.sqrt_mul hwpos.le]
  have hrhs_eq :
      (7 * (K : ℝ) * ((N : ℝ) / (d : ℝ))) / lb =
      (7 * 8192 * 64 : ℝ) * ((N : ℝ) * (d : ℝ) / ((K : ℝ) * ((K : ℝ) - 1))) * (K : ℝ) *
        (1 + (K : ℝ) * (2 / (w : ℝ) + 20 * (N : ℝ) / (d : ℝ) ^ 2)) ^ 2 := by
    dsimp only [lb]
    have h1K : 1 + (K : ℝ) * (2 / (w : ℝ) + 20 * (N : ℝ) / (d : ℝ) ^ 2) ≠ 0 := by positivity
    field_simp [hNpos.ne', hdpos.ne', hKK1_pos.ne', h1K]; ring
  rw [hrhs_eq]
  have hstep1 :
      (7 * 8192 * 64 : ℝ) * ((N : ℝ) * (d : ℝ) / ((K : ℝ) * ((K : ℝ) - 1))) * (K : ℝ) *
        (1 + (K : ℝ) * (2 / (w : ℝ) + 20 * (N : ℝ) / (d : ℝ) ^ 2)) ^ 2 ≤
      (7 * 8192 * 64 : ℝ) * ((N : ℝ) * (d : ℝ) / ((1 / 2 : ℝ) * (K : ℝ) ^ 2)) * (K : ℝ) *
        (k * (3 + 20 / t)) ^ 2 := by
    have hinv_le : (N : ℝ) * (d : ℝ) / ((K : ℝ) * ((K : ℝ) - 1)) ≤
        (N : ℝ) * (d : ℝ) / ((1 / 2 : ℝ) * (K : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hKK1_ge
    have hsq_le : (1 + (K : ℝ) * (2 / (w : ℝ) + 20 * (N : ℝ) / (d : ℝ) ^ 2)) ^ 2 ≤ (k * (3 + 20 / t)) ^ 2 := by
      have h0 : 0 ≤ 1 + (K : ℝ) * (2 / (w : ℝ) + 20 * (N : ℝ) / (d : ℝ) ^ 2) := by positivity
      nlinarith
    have hm1 := mul_le_mul_of_nonneg_left hinv_le (by norm_num : (0 : ℝ) ≤ 7 * 8192 * 64)
    have hm2 := mul_le_mul_of_nonneg_right hm1 hKpos.le
    exact mul_le_mul hm2 hsq_le (by positivity) (by positivity)
  refine le_trans hstep1 ?_
  have hsimp2 :
      (7 * 8192 * 64 : ℝ) * ((N : ℝ) * (d : ℝ) / ((1 / 2 : ℝ) * (K : ℝ) ^ 2)) * (K : ℝ) *
        (k * (3 + 20 / t)) ^ 2 =
      (7 * 8192 * 128 : ℝ) * k * (3 + 20 / t) ^ 2 * ((N : ℝ) * (d : ℝ) / (w : ℝ)) := by
    have hK_eq : (K : ℝ) = k * (w : ℝ) := by dsimp only [k]; field_simp [hwpos.ne']
    rw [hK_eq]
    have hkpos : 0 < k := by linarith
    field_simp [hwpos.ne', hkpos.ne']; ring
  rw [hsimp2, hd_eq]
  have hsqw : Real.sqrt (w : ℝ) / (w : ℝ) = 1 / Real.sqrt (w : ℝ) := by
    have hne : Real.sqrt (w : ℝ) ≠ 0 := by positivity
    rw [div_eq_div_iff hwpos.ne' hne, Real.mul_self_sqrt hwpos.le, one_mul]
  have hrew3 :
      (N : ℝ) * (Real.sqrt t * (Real.sqrt (w : ℝ) * Real.sqrt (N : ℝ))) / (w : ℝ) =
      Real.sqrt t * ((N : ℝ) * Real.sqrt (N : ℝ) / Real.sqrt (w : ℝ)) := by
    calc (N : ℝ) * (Real.sqrt t * (Real.sqrt (w : ℝ) * Real.sqrt (N : ℝ))) / (w : ℝ)
        = Real.sqrt t * ((Real.sqrt (w : ℝ) / (w : ℝ)) * ((N : ℝ) * Real.sqrt (N : ℝ))) := by ring
      _ = Real.sqrt t * ((1 / Real.sqrt (w : ℝ)) * ((N : ℝ) * Real.sqrt (N : ℝ))) := by rw [hsqw]
      _ = _ := by ring
  rw [hrew3]
  have hsqrt_t_lo : 1 ≤ Real.sqrt t := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht_lo
  have hsqrt_t_hi : Real.sqrt t ≤ 4 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have hpoly_t : (3 + 20 / t) ^ 2 * Real.sqrt t ≤ 556 := by
    have ht_inv : 1 / t ≤ 1 := by rw [div_le_one (by linarith)]; exact ht_lo
    have hsqrt_inv : 1 / Real.sqrt t ≤ 1 := by rw [div_le_one (by linarith)]; exact hsqrt_t_lo
    have hsqt_eq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt (by linarith)
    have ht_ne : t ≠ 0 := by linarith
    have hst_ne : Real.sqrt t ≠ 0 := by linarith
    have hexpand : (3 + 20 / t) ^ 2 * Real.sqrt t =
        9 * Real.sqrt t + 120 * (1 / Real.sqrt t) + 400 * ((1 / t) * (1 / Real.sqrt t)) := by
      have h1 : Real.sqrt t / t = 1 / Real.sqrt t := by
        rw [div_eq_div_iff ht_ne hst_ne, Real.mul_self_sqrt (by linarith), one_mul]
      calc (3 + 20 / t) ^ 2 * Real.sqrt t
          = 9 * Real.sqrt t + 120 * (Real.sqrt t / t) + 400 * ((1 / t) * (Real.sqrt t / t)) := by ring
        _ = _ := by rw [h1]
    rw [hexpand]
    have hprod1 : (1 / t) * (1 / Real.sqrt t) ≤ 1 := by
      simpa using mul_le_mul ht_inv hsqrt_inv (div_nonneg zero_le_one (Real.sqrt_nonneg t)) zero_le_one
    linarith
  have hconst : (7 * 8192 * 128 : ℝ) * k * ((3 + 20 / t) ^ 2 * Real.sqrt t) ≤ (10 ^ 11 : ℝ) := by
    have h1 : (7 * 8192 * 128 : ℝ) * k ≤ (7 * 8192 * 128 : ℝ) * 12 := by linarith
    have h2 : 0 ≤ (3 + 20 / t) ^ 2 * Real.sqrt t := mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
    have hprod : (7 * 8192 * 128 : ℝ) * k * ((3 + 20 / t) ^ 2 * Real.sqrt t) ≤
        (7 * 8192 * 128 : ℝ) * 12 * 556 :=
      mul_le_mul h1 hpoly_t h2 (by norm_num)
    linarith
  have hmul := mul_le_mul_of_nonneg_right hconst
    (show (0 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) / Real.sqrt (w : ℝ) by positivity)
  calc (7 * 8192 * 128 : ℝ) * k * (3 + 20 / t) ^ 2 *
        (Real.sqrt t * ((N : ℝ) * Real.sqrt (N : ℝ) / Real.sqrt (w : ℝ)))
      = ((7 * 8192 * 128 : ℝ) * k * ((3 + 20 / t) ^ 2 * Real.sqrt t)) *
          ((N : ℝ) * Real.sqrt (N : ℝ) / Real.sqrt (w : ℝ)) := by ring
    _ ≤ (10 ^ 11 : ℝ) * ((N : ℝ) * Real.sqrt (N : ℝ) / Real.sqrt (w : ℝ)) := hmul
    _ = (10 ^ 11 : ℝ) * (N : ℝ) * Real.sqrt (N : ℝ) / Real.sqrt (w : ℝ) := by ring

end
end VowParallelCollision
