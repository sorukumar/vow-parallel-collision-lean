/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import VowParallelCollision.Defs
public import VowParallelCollision.M1.DPAncestorTrees
public import VowParallelCollision.M3.AlgebraicOptima
public import VowParallelCollision.M3.JointTreeStirling
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Milestone M3: Algorithmic Bridge and Continuum Closed Form for `SFP`

Proves Theorem 6 conjuncts 1 and 2:
1. `sfpFiniteYield_le_scaled_pGoldDP`: the exact idealized `SFP` census `sfpFiniteYield N d w K₂`
   lower-bounds `(N / (2 w)) * pGoldDP` whenever `N - d ≤ L` and `f u = f v = y` with `y.val < d`.
2. `sfpFiniteYield_tendsto_sfpDistYield`: in the scaling limit `w → ∞`, `d / N → 0`,
   `d / √(w N) → c₁ > 0`, `(w + K₂) / w → β ≥ 1`, we have
   `sfpFiniteYield (N n) (d n) (w n) (K₂ n) → sfpDistYield c₁ β`.
-/

@[expose] public section

namespace VowParallelCollision

open scoped BigOperators Classical
open Filter MeasureTheory Set
noncomputable section

/-! ### Part A: Finite-`N` Algorithmic Bridge (`Theorem 6`, conjunct 1) -/

private lemma trailLen_eq_of_first_dp {N d : ℕ} (f : Fin N → Fin N) :
    ∀ (t L : ℕ) (x : Fin N), t + 1 ≤ L →
      (∀ k : ℕ, 1 ≤ k → k ≤ t → d ≤ (f^[k] x).val) →
      (f^[t + 1] x).val < d →
      trailLen d f L x = t + 1
  | 0, L, x, hL, _, hdp => by
    cases L with
    | zero => omega
    | succ L' =>
      simp only [trailLen]
      have hfx : (f x).val < d := by simpa using hdp
      simp [hfx]
  | t + 1, L, x, hL, hnon, hdp => by
    cases L with
    | zero => omega
    | succ L' =>
      simp only [trailLen]
      have hfx : ¬ ((f x).val < d) := by
        have h1 := hnon 1 le_rfl (by omega)
        simp only [Function.iterate_one] at h1
        omega
      simp only [hfx, ↓reduceIte]
      have ih := trailLen_eq_of_first_dp f t L' (f x) (by omega)
        (fun k hk1 hkt => by
          have := hnon (k + 1) (by omega) (by omega)
          rwa [Function.iterate_succ_apply] at this)
        (by rwa [← Function.iterate_succ_apply])
      omega

private lemma mem_nonDPAnc_trail_props {N d L : ℕ} (hdN : d ≤ N) (hL : N - d ≤ L)
    {f : Fin N → Fin N} {u y x : Fin N}
    (hu : d ≤ u.val) (hy : y.val < d) (hfu : f u = y) (hx : x ∈ nonDPAnc d f u) :
    ∃ t : ℕ, t + 1 ≤ N - d ∧ f^[t] x = u ∧ trailLen d f L x = t + 1 ∧
      f^[trailLen d f L x] x = y := by
  have hex : ∃ t : ℕ, (∀ i < t, d ≤ (f^[i] x).val) ∧ f^[t] x = u :=
    (Finset.mem_filter.mp hx).2
  let t := Nat.find hex
  obtain ⟨hnon, hreach⟩ := Nat.find_spec hex
  have hinj : Function.Injective (fun i : Fin (t + 1) => f^[i.val] x) := by
    intro a b hab
    dsimp only at hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have ht' : t - (b.val - a.val) < t := by omega
      have hreach' : f^[t - (b.val - a.val)] x = u := by
        have h1 : t = (t - b.val) + b.val := by omega
        have h2 : t - (b.val - a.val) = (t - b.val) + a.val := by omega
        rw [h2, Function.iterate_add_apply, hab, ← Function.iterate_add_apply, ← h1, hreach]
      exact Nat.find_min hex ht' ⟨fun i hi => hnon i (by omega), hreach'⟩
    · have ht' : t - (a.val - b.val) < t := by omega
      have hreach' : f^[t - (a.val - b.val)] x = u := by
        have h1 : t = (t - a.val) + a.val := by omega
        have h2 : t - (a.val - b.val) = (t - a.val) + b.val := by omega
        rw [h2, Function.iterate_add_apply, ← hab, ← Function.iterate_add_apply, ← h1, hreach]
      exact Nat.find_min hex ht' ⟨fun i hi => hnon i (by omega), hreach'⟩
  have hsub : Finset.univ.image (fun i : Fin (t + 1) => f^[i.val] x) ⊆ nonDPSet N d := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases hilt : i.val < t
    · exact hnon i.val hilt
    · have hieq : i.val = t := by omega
      rw [hieq, hreach]; exact hu
  have ht_le : t + 1 ≤ N - d := by
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
      card_nonDPSet hdN] at hcard
    exact hcard
  have hdp_step : f^[t + 1] x = y := by
    rw [Function.iterate_succ_apply', hreach, hfu]
  have hlen : trailLen d f L x = t + 1 := by
    refine trailLen_eq_of_first_dp f t L x (le_trans ht_le hL) (fun k _ hkt => ?_)
      (by rw [hdp_step]; exact hy)
    by_cases hlt : k < t
    · exact hnon k hlt
    · have hkeq : k = t := by omega
      rw [hkeq, hreach]; exact hu
  exact ⟨t, ht_le, hreach, hlen, by rw [hlen, hdp_step]⟩

private def treeHitEvent {N w K₂ : ℕ} (S₁ S₂ : Finset (Fin N))
    (x₁ : Fin w → Fin N) (x₂ : Fin K₂ → Fin N) : Prop :=
  ((∃ i : Fin w, x₁ i ∈ S₁) ∧ (∃ j : Fin w, x₁ j ∈ S₂)) ∨
  ((∃ i : Fin w, x₁ i ∈ S₁) ∧ (∃ j : Fin K₂, x₂ j ∈ S₂)) ∨
  ((∃ i : Fin w, x₁ i ∈ S₂) ∧ (∃ j : Fin K₂, x₂ j ∈ S₁))

private lemma card_avoid_fun {N m : ℕ} (S : Finset (Fin N)) :
    (Finset.univ.filter (fun x : Fin m → Fin N => ∀ i : Fin m, x i ∉ S)).card =
      (N - S.card) ^ m := by
  let T : Finset (Fin N) := Finset.univ \ S
  have hTcard : T.card = N - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  let e : {x : Fin m → Fin N // x ∈ Finset.univ.filter (fun x : Fin m → Fin N => ∀ i, x i ∉ S)} ≃
      (Fin m → ↥T) :=
    { toFun := fun x i => ⟨x.1 i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.2).2 i⟩⟩
      invFun := fun y => ⟨fun i => (y i).1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun i => (Finset.mem_sdiff.mp (y i).2).2⟩⟩
      left_inv := fun x => by ext i; rfl
      right_inv := fun y => by ext i; rfl }
  have hc := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hTcard] at hc
  exact hc

private lemma treeHitEvent_prob_eq {N w K₂ : ℕ} (hN : 1 ≤ N)
    {S₁ S₂ : Finset (Fin N)} (hdisj : Disjoint S₁ S₂) :
    ((Finset.univ.filter (fun q : (Fin w → Fin N) × (Fin K₂ → Fin N) =>
      treeHitEvent S₁ S₂ q.1 q.2)).card : ℝ) / (N : ℝ) ^ (w + K₂) =
      sfpTreeHitProb N w K₂ S₁.card S₂.card := by
  set k₁ := S₁.card
  set k₂ := S₂.card
  have hk12 : k₁ + k₂ ≤ N := by
    have h := Finset.card_le_univ (S₁ ∪ S₂)
    rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at h
    exact h
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let Hit := Finset.univ.filter (fun q : (Fin w → Fin N) × (Fin K₂ → Fin N) =>
    treeHitEvent S₁ S₂ q.1 q.2)
  let Miss := Finset.univ.filter (fun q : (Fin w → Fin N) × (Fin K₂ → Fin N) =>
    ¬ treeHitEvent S₁ S₂ q.1 q.2)
  let M₀ := (Finset.univ.filter (fun x₁ : Fin w → Fin N => ∀ i, x₁ i ∉ S₁ ∪ S₂)) ×ˢ
    (Finset.univ : Finset (Fin K₂ → Fin N))
  let M₁ := (Finset.univ.filter (fun x₁ : Fin w → Fin N =>
      (∃ i, x₁ i ∈ S₁) ∧ (∀ i, x₁ i ∉ S₂))) ×ˢ
    (Finset.univ.filter (fun x₂ : Fin K₂ → Fin N => ∀ j, x₂ j ∉ S₂))
  let M₂ := (Finset.univ.filter (fun x₁ : Fin w → Fin N =>
      (∃ i, x₁ i ∈ S₂) ∧ (∀ i, x₁ i ∉ S₁))) ×ˢ
    (Finset.univ.filter (fun x₂ : Fin K₂ → Fin N => ∀ j, x₂ j ∉ S₁))
  have hMiss_eq : Miss = M₀ ∪ (M₁ ∪ M₂) := by
    apply Finset.ext
    rintro ⟨x₁, x₂⟩
    dsimp only [Miss, M₀, M₁, M₂]
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and, and_true]
    dsimp only [treeHitEvent]
    constructor
    · intro hnot
      by_cases h1 : ∃ i : Fin w, x₁ i ∈ S₁
      · right; left
        have h2 : ∀ i : Fin w, x₁ i ∉ S₂ := fun i hi => hnot (Or.inl ⟨h1, ⟨i, hi⟩⟩)
        have h3 : ∀ j : Fin K₂, x₂ j ∉ S₂ := fun j hj => hnot (Or.inr (Or.inl ⟨h1, ⟨j, hj⟩⟩))
        exact ⟨⟨h1, h2⟩, h3⟩
      · by_cases h2 : ∃ i : Fin w, x₁ i ∈ S₂
        · right; right
          have h1' : ∀ i : Fin w, x₁ i ∉ S₁ := fun i hi => h1 ⟨i, hi⟩
          have h3 : ∀ j : Fin K₂, x₂ j ∉ S₁ := fun j hj => hnot (Or.inr (Or.inr ⟨h2, ⟨j, hj⟩⟩))
          exact ⟨⟨h2, h1'⟩, h3⟩
        · left
          intro i hi
          rcases hi with hi1 | hi2
          · exact h1 ⟨i, hi1⟩
          · exact h2 ⟨i, hi2⟩
    · rintro (h0 | ⟨⟨_, hno2⟩, hno2'⟩ | ⟨⟨_, hno1⟩, hno1'⟩)
      · rintro (⟨⟨i, hi⟩, _⟩ | ⟨⟨i, hi⟩, _⟩ | ⟨⟨i, hi⟩, _⟩)
        · exact h0 i (Or.inl hi)
        · exact h0 i (Or.inl hi)
        · exact h0 i (Or.inr hi)
      · rintro (⟨_, ⟨j, hj⟩⟩ | ⟨_, ⟨j, hj⟩⟩ | ⟨⟨i, hi⟩, _⟩)
        · exact hno2 j hj
        · exact hno2' j hj
        · exact hno2 i hi
      · rintro (⟨⟨i, hi⟩, _⟩ | ⟨⟨i, hi⟩, _⟩ | ⟨_, ⟨j, hj⟩⟩)
        · exact hno1 i hi
        · exact hno1 i hi
        · exact hno1' j hj
  have hdisj12 : Disjoint M₁ M₂ := by
    rw [Finset.disjoint_left]
    intro ⟨x₁, x₂⟩ h1 h2
    have h1a := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
    have h2a := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
    obtain ⟨j, hj⟩ := h1a.1
    exact h2a.2 j hj
  have hdisj0 : Disjoint M₀ (M₁ ∪ M₂) := by
    rw [Finset.disjoint_left]
    intro ⟨x₁, x₂⟩ h0 h12
    have h0a := (Finset.mem_filter.mp (Finset.mem_product.mp h0).1).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · obtain ⟨i, hi⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2.1
      exact h0a i (Finset.mem_union_left _ hi)
    · obtain ⟨i, hi⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2.1
      exact h0a i (Finset.mem_union_right _ hi)
  have hM0_card : M₀.card = (N - (k₁ + k₂)) ^ w * N ^ K₂ := by
    rw [Finset.card_product, card_avoid_fun, Finset.card_union_of_disjoint hdisj,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hM1_card : M₁.card = ((N - k₂) ^ w - (N - (k₁ + k₂)) ^ w) * (N - k₂) ^ K₂ := by
    rw [Finset.card_product, card_avoid_fun]
    congr 1
    let A := Finset.univ.filter (fun x₁ : Fin w → Fin N => ∀ i, x₁ i ∉ S₂)
    let B := Finset.univ.filter (fun x₁ : Fin w → Fin N => ∀ i, x₁ i ∉ S₁ ∪ S₂)
    have hBA : B ⊆ A := fun x₁ hx => by
      have h := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => h i (Finset.mem_union_right _ hi)⟩
    have hdiff : Finset.univ.filter (fun x₁ : Fin w → Fin N => (∃ i, x₁ i ∈ S₁) ∧ ∀ i, x₁ i ∉ S₂) =
        A \ B := by
      ext x₁
      simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union]
      constructor
      · rintro ⟨⟨i, hi⟩, hno2⟩
        exact ⟨hno2, fun hall => hall i (Or.inl hi)⟩
      · rintro ⟨hno2, hnotall⟩
        refine ⟨?_, hno2⟩
        by_contra hno1
        apply hnotall
        intro i hi
        rcases hi with h1 | h2
        · exact hno1 ⟨i, h1⟩
        · exact hno2 i h2
    rw [hdiff, Finset.card_sdiff_of_subset hBA, card_avoid_fun, card_avoid_fun,
      Finset.card_union_of_disjoint hdisj]
  have hM2_card : M₂.card = ((N - k₁) ^ w - (N - (k₁ + k₂)) ^ w) * (N - k₁) ^ K₂ := by
    rw [Finset.card_product, card_avoid_fun]
    congr 1
    let A := Finset.univ.filter (fun x₁ : Fin w → Fin N => ∀ i, x₁ i ∉ S₁)
    let B := Finset.univ.filter (fun x₁ : Fin w → Fin N => ∀ i, x₁ i ∉ S₁ ∪ S₂)
    have hBA : B ⊆ A := fun x₁ hx => by
      have h := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => h i (Finset.mem_union_left _ hi)⟩
    have hdiff : Finset.univ.filter (fun x₁ : Fin w → Fin N => (∃ i, x₁ i ∈ S₂) ∧ ∀ i, x₁ i ∉ S₁) =
        A \ B := by
      ext x₁
      simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union]
      constructor
      · rintro ⟨⟨i, hi⟩, hno1⟩
        exact ⟨hno1, fun hall => hall i (Or.inr hi)⟩
      · rintro ⟨hno1, hnotall⟩
        refine ⟨?_, hno1⟩
        by_contra hno2
        apply hnotall
        intro i hi
        rcases hi with h1 | h2
        · exact hno1 i h1
        · exact hno2 ⟨i, h2⟩
    rw [hdiff, Finset.card_sdiff_of_subset hBA, card_avoid_fun, card_avoid_fun,
      Finset.card_union_of_disjoint hdisj]
  have hMiss_card : Miss.card = M₀.card + M₁.card + M₂.card := by
    rw [hMiss_eq, Finset.card_union_of_disjoint hdisj0, Finset.card_union_of_disjoint hdisj12]
    omega
  have htot : Hit.card + Miss.card = N ^ (w + K₂) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ((Fin w → Fin N) × (Fin K₂ → Fin N))))
      (fun q => treeHitEvent S₁ S₂ q.1 q.2)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← pow_add] at h
    exact h
  have hHit_real : (Hit.card : ℝ) = (N : ℝ) ^ (w + K₂) -
      ((M₀.card : ℝ) + (M₁.card : ℝ) + (M₂.card : ℝ)) := by
    have h1 : (Hit.card : ℝ) + (Miss.card : ℝ) = (N : ℝ) ^ (w + K₂) := by exact_mod_cast htot
    have h2 : (Miss.card : ℝ) = (M₀.card : ℝ) + (M₁.card : ℝ) + (M₂.card : ℝ) := by
      exact_mod_cast hMiss_card
    linarith
  have hpow_le1 : (N - (k₁ + k₂)) ^ w ≤ (N - k₂) ^ w := Nat.pow_le_pow_left (by omega) w
  have hpow_le2 : (N - (k₁ + k₂)) ^ w ≤ (N - k₁) ^ w := Nat.pow_le_pow_left (by omega) w
  have hM0_r : (M₀.card : ℝ) = ((N : ℝ) - ((k₁ + k₂ : ℕ) : ℝ)) ^ w * (N : ℝ) ^ K₂ := by
    rw [hM0_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hk12]
  have hM1_r : (M₁.card : ℝ) =
      (((N : ℝ) - (k₂ : ℝ)) ^ w - ((N : ℝ) - ((k₁ + k₂ : ℕ) : ℝ)) ^ w) * ((N : ℝ) - (k₂ : ℝ)) ^ K₂ := by
    rw [hM1_card, Nat.cast_mul, Nat.cast_sub hpow_le1, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_sub (by omega), Nat.cast_sub hk12]
  have hM2_r : (M₂.card : ℝ) =
      (((N : ℝ) - (k₁ : ℝ)) ^ w - ((N : ℝ) - ((k₁ + k₂ : ℕ) : ℝ)) ^ w) * ((N : ℝ) - (k₁ : ℝ)) ^ K₂ := by
    rw [hM2_card, Nat.cast_mul, Nat.cast_sub hpow_le2, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_sub (by omega), Nat.cast_sub hk12]
  have hqa : 1 - (k₁ : ℝ) / (N : ℝ) = ((N : ℝ) - (k₁ : ℝ)) / (N : ℝ) := by
    field_simp [hNpos.ne']
  have hqb : 1 - (k₂ : ℝ) / (N : ℝ) = ((N : ℝ) - (k₂ : ℝ)) / (N : ℝ) := by
    field_simp [hNpos.ne']
  have hqab : 1 - ((k₁ + k₂ : ℕ) : ℝ) / (N : ℝ) = ((N : ℝ) - ((k₁ + k₂ : ℕ) : ℝ)) / (N : ℝ) := by
    field_simp [hNpos.ne']
  change (Hit.card : ℝ) / (N : ℝ) ^ (w + K₂) = sfpTreeHitProb N w K₂ k₁ k₂
  unfold sfpTreeHitProb
  dsimp only
  rw [hHit_real, hM0_r, hM1_r, hM2_r, hqa, hqb, hqab]
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  rw [pow_add, div_pow, div_pow, div_pow, div_pow, div_pow]
  field_simp [hNne]
  ring

/-- **Theorem 6 (conjunct 1).** Algorithmic bridge: for `N - d ≤ L` and `f u = f v = y` with
`y.val < d`, the exact idealized census `sfpFiniteYield N d w K₂` lower-bounds `(N / (2 w)) * pGoldDP`. -/
theorem sfpFiniteYield_le_scaled_pGoldDP {N d L w K₂ : ℕ}
    (hd1 : 1 ≤ d) (hdN : d + 2 ≤ N) (hL : N - d ≤ L) (hw : 1 ≤ w)
    (u v y : Fin N) (huv : u ≠ v) (hu : d ≤ u.val) (hv : d ≤ v.val) (hy : y.val < d) :
    let Fyy := Finset.univ.filter (fun f : Fin N → Fin N => f u = y ∧ f v = y)
    sfpFiniteYield N d w K₂ ≤ ((N : ℝ) / (2 * (w : ℝ))) *
      (((Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin w → Fin N) × (Fin K₂ → Fin N) =>
        p.1 u = y ∧ p.1 v = y ∧ sfpDetects (d := d) (L := L) p.1 p.2.1 p.2.2 u v)).card : ℝ) /
        ((Fyy.card : ℝ) * (N : ℝ) ^ (w + K₂))) := by
  intro Fyy
  have hN1 : 1 ≤ N := by omega
  have hL1 : 1 ≤ L := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hwpos : (0 : ℝ) < (w : ℝ) := by positivity
  have hFyy_card : Fyy.card = N ^ (N - 2) := card_Fyy_eq huv y
  have hFyy_pos : (0 : ℝ) < (Fyy.card : ℝ) := by
    rw [hFyy_card]; positivity
  unfold sfpFiniteYield
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set M := N - d
  let Good := Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin w → Fin N) × (Fin K₂ → Fin N) =>
    p.1 u = y ∧ p.1 v = y ∧ sfpDetects (d := d) (L := L) p.1 p.2.1 p.2.2 u v)
  -- For every `f ∈ Fyy`, `nonDPAnc d f u` and `nonDPAnc d f v` are disjoint, nonempty, sum ≤ `M`,
  -- and `treeHitEvent` implies `sfpDetects`.
  have hf_props : ∀ f ∈ Fyy,
      Disjoint (nonDPAnc d f u) (nonDPAnc d f v) ∧
      1 ≤ (nonDPAnc d f u).card ∧ 1 ≤ (nonDPAnc d f v).card ∧
      (nonDPAnc d f u).card + (nonDPAnc d f v).card ≤ M ∧
      ∀ (x₁ : Fin w → Fin N) (x₂ : Fin K₂ → Fin N),
        treeHitEvent (nonDPAnc d f u) (nonDPAnc d f v) x₁ x₂ →
        sfpDetects (d := d) (L := L) f x₁ x₂ u v := by
    intro f hf
    obtain ⟨hfu, hfv⟩ := (Finset.mem_filter.mp hf).2
    let A : Finset (Fin N) := ((nonDPSet N d).erase u).erase v
    have hu_eq : nonDPAnc d f u = ancOn A f u := by
      rw [nonDPAnc_eq_branchAnc_of_dp_image hu hy hfv, branchAnc_eq_ancOn]
    have hv_eq : nonDPAnc d f v = ancOn A f v := by
      rw [nonDPAnc_eq_branchAnc_of_dp_image hv hy hfu, branchAnc_eq_ancOn, Finset.erase_right_comm]
    have huA : u ∉ A := fun h => Finset.notMem_erase u (nonDPSet N d) (Finset.mem_of_mem_erase h)
    have hvA : v ∉ A := Finset.notMem_erase v ((nonDPSet N d).erase u)
    have hdisj : Disjoint (nonDPAnc d f u) (nonDPAnc d f v) := by
      rw [hu_eq, hv_eq]; exact ancOn_disjoint f huv huA hvA
    have hu_mem : u ∈ nonDPAnc d f u := by rw [hu_eq]; exact mem_ancOn_self A f u
    have hv_mem : v ∈ nonDPAnc d f v := by rw [hv_eq]; exact mem_ancOn_self A f v
    have hu_pos : 1 ≤ (nonDPAnc d f u).card := Finset.card_pos.mpr ⟨u, hu_mem⟩
    have hv_pos : 1 ≤ (nonDPAnc d f v).card := Finset.card_pos.mpr ⟨v, hv_mem⟩
    have hsub_u : nonDPAnc d f u ⊆ nonDPSet N d := by
      intro z hz
      by_cases hzu : z = u
      · subst hzu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
      · have hzA : z ∈ A := by
          rw [hu_eq] at hz
          exact ancOn_erase_subset A f u (Finset.mem_erase.mpr ⟨hzu, hz⟩)
        exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzA)
    have hsub_v : nonDPAnc d f v ⊆ nonDPSet N d := by
      intro z hz
      by_cases hzv : z = v
      · subst hzv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      · have hzA : z ∈ A := by
          rw [hv_eq] at hz
          exact ancOn_erase_subset A f v (Finset.mem_erase.mpr ⟨hzv, hz⟩)
        exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzA)
    have hsum_le : (nonDPAnc d f u).card + (nonDPAnc d f v).card ≤ M := by
      rw [← Finset.card_union_of_disjoint hdisj]
      have hcard := Finset.card_le_card (Finset.union_subset hsub_u hsub_v)
      rwa [card_nonDPSet (by omega)] at hcard
    have hcollide : ∀ x z : Fin N, x ∈ nonDPAnc d f u → z ∈ nonDPAnc d f v →
        trailsCollideAt d L f x z u v := by
      intro x z hx hz
      obtain ⟨t₁, _, hr₁, hl₁, hy₁⟩ := mem_nonDPAnc_trail_props (by omega) hL hu hy hfu hx
      obtain ⟨t₂, _, hr₂, hl₂, hy₂⟩ := mem_nonDPAnc_trail_props (by omega) hL hv hy hfv hz
      refine ⟨⟨hL1, by rw [hy₁]; exact hy⟩, ⟨hL1, by rw [hy₂]; exact hy⟩,
        by rw [hy₁, hy₂], huv, by rw [hfu, hfv], ⟨t₁, by omega, hr₁⟩, ⟨t₂, by omega, hr₂⟩⟩
    refine ⟨hdisj, hu_pos, hv_pos, hsum_le, ?_⟩
    intro x₁ x₂ hhit
    rcases hhit with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    · have hij : i ≠ j := by
        intro heq; subst heq
        exact Finset.disjoint_left.mp hdisj hi hj
      exact Or.inl ⟨i, j, hij, hcollide (x₁ i) (x₁ j) hi hj⟩
    · exact Or.inr ⟨i, j, Or.inl (hcollide (x₁ i) (x₂ j) hi hj)⟩
    · exact Or.inr ⟨i, j, Or.inr (hcollide (x₂ j) (x₁ i) hj hi)⟩
  -- Fiber decomposition of `Good` over `f ∈ Fyy`.
  have hGood_ge : ∑ f ∈ Fyy,
      (Finset.univ.filter (fun q : (Fin w → Fin N) × (Fin K₂ → Fin N) =>
        treeHitEvent (nonDPAnc d f u) (nonDPAnc d f v) q.1 q.2)).card ≤ Good.card := by
    have hGood_eq : Good.card = ∑ f ∈ Fyy,
        (Finset.univ.filter (fun q : (Fin w → Fin N) × (Fin K₂ → Fin N) =>
          sfpDetects (d := d) (L := L) f q.1 q.2 u v)).card := by
      have hsub : Good = Fyy.biUnion (fun f =>
          (Finset.univ.filter (fun q : (Fin w → Fin N) × (Fin K₂ → Fin N) =>
            sfpDetects (d := d) (L := L) f q.1 q.2 u v)).map
            ⟨fun q => (f, q), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        ext ⟨f, x₁, x₂⟩
        simp only [Good, Fyy, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_map,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨f, ⟨h1, h2⟩, (x₁, x₂), h3, rfl⟩
        · rintro ⟨f', ⟨h1, h2⟩, ⟨x₁', x₂'⟩, h3, heq⟩
          obtain ⟨rfl, hq⟩ := Prod.mk.inj heq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
          exact ⟨h1, h2, h3⟩
      rw [hsub, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun f _ => Finset.card_map _
      · intro f₁ _ f₂ _ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hp1
        obtain ⟨_, _, heq⟩ := Finset.mem_map.mp hp2
        exact hne (Prod.mk.inj heq).1.symm
    rw [hGood_eq]
    refine Finset.sum_le_sum fun f hf => Finset.card_le_card fun ⟨x₁, x₂⟩ hq => ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf_props f hf).2.2.2.2 x₁ x₂ (Finset.mem_filter.mp hq).2⟩
  -- Rewrite the LHS double sum as an average over `f ∈ Fyy`.
  have hFyy_sum :
      ∑ k₁ ∈ Finset.Icc 1 (M - 1), ∑ k₂ ∈ Finset.Icc 1 (M - k₁),
        jointTreeProb N d k₁ k₂ * sfpTreeHitProb N w K₂ k₁ k₂ =
      (∑ f ∈ Fyy, sfpTreeHitProb N w K₂ (nonDPAnc d f u).card (nonDPAnc d f v).card) /
        (Fyy.card : ℝ) := by
    have hpart : ∑ f ∈ Fyy, sfpTreeHitProb N w K₂ (nonDPAnc d f u).card (nonDPAnc d f v).card =
        ∑ k₁ ∈ Finset.Icc 1 (M - 1), ∑ k₂ ∈ Finset.Icc 1 (M - k₁),
          ((Fyy.filter (fun f => (nonDPAnc d f u).card = k₁ ∧ (nonDPAnc d f v).card = k₂)).card : ℝ) *
            sfpTreeHitProb N w K₂ k₁ k₂ := by
      let S := (Finset.Icc 1 (M - 1)).sigma (fun k₁ => Finset.Icc 1 (M - k₁))
      have hS_eq : ∑ k₁ ∈ Finset.Icc 1 (M - 1), ∑ k₂ ∈ Finset.Icc 1 (M - k₁),
            ((Fyy.filter (fun f => (nonDPAnc d f u).card = k₁ ∧ (nonDPAnc d f v).card = k₂)).card : ℝ) *
              sfpTreeHitProb N w K₂ k₁ k₂ =
          ∑ p ∈ S, ∑ f ∈ Fyy.filter (fun f => (nonDPAnc d f u).card = p.1 ∧ (nonDPAnc d f v).card = p.2),
            sfpTreeHitProb N w K₂ (nonDPAnc d f u).card (nonDPAnc d f v).card := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
        have hconst : ∑ f ∈ Fyy.filter (fun f => (nonDPAnc d f u).card = k₁ ∧ (nonDPAnc d f v).card = k₂),
              sfpTreeHitProb N w K₂ (nonDPAnc d f u).card (nonDPAnc d f v).card =
            ∑ _f ∈ Fyy.filter (fun f => (nonDPAnc d f u).card = k₁ ∧ (nonDPAnc d f v).card = k₂),
              sfpTreeHitProb N w K₂ k₁ k₂ :=
          Finset.sum_congr rfl fun f hf => by
            obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hf).2
            rw [h1, h2]
        rw [hconst, Finset.sum_const, nsmul_eq_mul]
      rw [hS_eq, ← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext f
        simp only [S, Finset.mem_biUnion, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter]
        constructor
        · intro hf
          have hp := hf_props f hf
          have h1 := hp.2.1
          have h2 := hp.2.2.1
          have hsum := hp.2.2.2.1
          refine ⟨⟨(nonDPAnc d f u).card, (nonDPAnc d f v).card⟩, ?_, ⟨hf, rfl, rfl⟩⟩
          dsimp only
          exact ⟨⟨h1, by omega⟩, ⟨h2, by omega⟩⟩
        · rintro ⟨_, _, hf, _, _⟩
          exact hf
      · intro p₁ _ p₂ _ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro f hf1 hf2
        obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp hf1).2
        obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp hf2).2
        apply hne
        have heq1 : p₁.1 = p₂.1 := h1a.symm.trans h2a
        have heq2 : p₁.2 = p₂.2 := h1b.symm.trans h2b
        cases p₁; cases p₂; dsimp only at heq1 heq2; subst heq1; subst heq2; rfl
    rw [hpart, Finset.sum_div]
    refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
    have hk₁' := Finset.mem_Icc.mp hk₁
    have hk₂' := Finset.mem_Icc.mp hk₂
    rw [mul_div_right_comm]
    congr 1
    exact (condProb_nonDPAnc_pair_Fyy hd1 hdN u v y huv hu hv hy k₁ k₂ hk₁'.1 hk₂'.1 (by omega)).symm
  rw [hFyy_sum]
  have hsum_eq : ∑ f ∈ Fyy, sfpTreeHitProb N w K₂ (nonDPAnc d f u).card (nonDPAnc d f v).card =
      (∑ f ∈ Fyy, ((Finset.univ.filter (fun q : (Fin w → Fin N) × (Fin K₂ → Fin N) =>
        treeHitEvent (nonDPAnc d f u) (nonDPAnc d f v) q.1 q.2)).card : ℝ)) / (N : ℝ) ^ (w + K₂) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun f hf => ?_
    exact (treeHitEvent_prob_eq hN1 (hf_props f hf).1).symm
  rw [hsum_eq, div_div, mul_comm ((N : ℝ) ^ (w + K₂)) (Fyy.card : ℝ)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast hGood_ge

/-! ### Part B: Exact 1D Borel Integral Evaluation (`phiSFP`) -/

private lemma integrableOn_inv_sqrt_mul_exp {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun a : ℝ => (1 / Real.sqrt a) * Real.exp (-c * a)) (Set.Ioi (0 : ℝ)) volume := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
    (Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)).symm
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · have hrpow : IntegrableOn (fun a : ℝ => a ^ (-(1 / 2 : ℝ))) (Set.Ioc (0 : ℝ) 1) volume := by
      have hi : IntervalIntegrable (fun a : ℝ => a ^ (-(1 / 2 : ℝ))) volume (0 : ℝ) 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      exact hi.1
    refine hrpow.mono' ?_ ?_
    · exact ((measurable_const.div Real.continuous_sqrt.measurable).mul
        (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun a ha => ?_
      have ha0 : 0 < a := ha.1
      rw [Real.norm_of_nonneg (by positivity)]
      have hexp1 : Real.exp (-c * a) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hsqrt_eq : 1 / Real.sqrt a = a ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg ha0.le]
      calc (1 / Real.sqrt a) * Real.exp (-c * a)
          ≤ (1 / Real.sqrt a) * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
        _ = a ^ (-(1 / 2 : ℝ)) := by rw [mul_one, hsqrt_eq]
  · have hexp_int : IntegrableOn (fun a : ℝ => Real.exp (-c * a)) (Set.Ioi (1 : ℝ)) volume :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 1
    refine hexp_int.mono' ?_ ?_
    · exact ((measurable_const.div Real.continuous_sqrt.measurable).mul
        (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_
      have ha1 : 1 < a := ha
      rw [Real.norm_of_nonneg (by positivity)]
      have hsq1 : (1 : ℝ) ≤ Real.sqrt a := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1.le
      have hinv1 : 1 / Real.sqrt a ≤ 1 := by
        rw [div_le_one (by positivity)]; exact hsq1
      calc (1 / Real.sqrt a) * Real.exp (-c * a)
          ≤ 1 * Real.exp (-c * a) := mul_le_mul_of_nonneg_right hinv1 (Real.exp_pos _).le
        _ = Real.exp (-c * a) := one_mul _

private lemma integral_inv_sqrt_mul_exp {c : ℝ} (_hc : 0 < c) :
    ∫ a in Set.Ioi (0 : ℝ), (1 / Real.sqrt a) * Real.exp (-c * a) = Real.sqrt (Real.pi / c) := by
  let g : ℝ → ℝ := fun a => (1 / Real.sqrt a) * Real.exp (-c * a)
  have hsub := integral_comp_rpow_Ioi_of_pos (g := g) (p := (2 : ℝ)) (by norm_num)
  have hsimp : ∫ x in Set.Ioi (0 : ℝ), ((2 : ℝ) * x ^ ((2 : ℝ) - 1)) • g (x ^ (2 : ℝ)) =
      2 * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := mem_Ioi.mp hx
    simp only [g, smul_eq_mul]
    have hpow2 : x ^ (2 : ℝ) = x ^ (2 : ℕ) := by simp
    have hpow1 : x ^ ((2 : ℝ) - 1) = x := by norm_num
    rw [hpow2, hpow1, Real.sqrt_sq hx0.le]
    field_simp [hx0.ne']
  rw [hsimp, integral_gaussian_Ioi c] at hsub
  dsimp only [g] at hsub
  linarith

private lemma integrableOn_borel_one_sub_exp {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun a : ℝ =>
      (1 / Real.sqrt (2 * Real.pi)) * (1 / (a * Real.sqrt a)) *
        Real.exp (-a / 2) * (1 - Real.exp (-s * a))) (Set.Ioi (0 : ℝ)) volume := by
  have hdom : IntegrableOn (fun a : ℝ =>
      (s / Real.sqrt (2 * Real.pi)) * ((1 / Real.sqrt a) * Real.exp (-(1 / 2 : ℝ) * a)))
      (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_inv_sqrt_mul_exp (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  refine hdom.mono' ?_ ?_
  · exact ((((measurable_const.mul (measurable_const.div (measurable_id.mul Real.continuous_sqrt.measurable))).mul
      (Real.measurable_exp.comp (measurable_id.neg.div_const 2))).mul
      (measurable_const.sub (Real.measurable_exp.comp (measurable_const.mul measurable_id))))).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_
    have ha0 : 0 < a := mem_Ioi.mp ha
    have h1sub_nn : 0 ≤ 1 - Real.exp (-s * a) := by
      have : Real.exp (-s * a) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    have h1sub_le : 1 - Real.exp (-s * a) ≤ s * a := by
      have := Real.add_one_le_exp (-s * a)
      linarith
    rw [Real.norm_of_nonneg (by positivity)]
    have hrew : -a / 2 = -(1 / 2 : ℝ) * a := by ring
    rw [hrew]
    have hstep : (1 / Real.sqrt (2 * Real.pi)) * (1 / (a * Real.sqrt a)) *
        Real.exp (-(1 / 2 : ℝ) * a) * (1 - Real.exp (-s * a)) ≤
        (1 / Real.sqrt (2 * Real.pi)) * (1 / (a * Real.sqrt a)) *
        Real.exp (-(1 / 2 : ℝ) * a) * (s * a) :=
      mul_le_mul_of_nonneg_left h1sub_le (by positivity)
    refine le_trans hstep (le_of_eq ?_)
    field_simp [ha0.ne']

private lemma integral_borel_phiSFP {s : ℝ} (hs : 0 ≤ s) :
    ∫ a in Set.Ioi (0 : ℝ),
      (1 / Real.sqrt (2 * Real.pi)) * (1 / (a * Real.sqrt a)) *
        Real.exp (-a / 2) * (1 - Real.exp (-s * a)) = phiSFP s := by
  let G : ℝ → ℝ → ℝ := fun a t =>
    (1 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt a) * Real.exp (-(1 / 2 + t) * a)
  -- Express `1 - exp(-s * a)` as an integral over `t ∈ Ioc 0 s`.
  have hinner : ∀ a : ℝ, 0 < a →
      (1 / Real.sqrt (2 * Real.pi)) * (1 / (a * Real.sqrt a)) *
        Real.exp (-a / 2) * (1 - Real.exp (-s * a)) =
      ∫ t in Set.Ioc (0 : ℝ) s, G a t := by
    intro a ha
    have hftc : ∫ t in (0 : ℝ)..s, a * Real.exp (-t * a) = 1 - Real.exp (-s * a) := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) s,
          HasDerivAt (fun x : ℝ => -Real.exp (-x * a)) (a * Real.exp (-t * a)) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => -x * a) (-a) t := by
          simpa using (hasDerivAt_id t).neg.mul_const a
        have h2 := (h1.exp).neg
        convert h2 using 1; ring
      have hint : IntervalIntegrable (fun t : ℝ => a * Real.exp (-t * a)) volume (0 : ℝ) s :=
        (continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp; ring
    rw [← hftc, intervalIntegral.integral_of_le hs, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    dsimp only [G]
    have hexp : Real.exp (-a / 2) * Real.exp (-t * a) = Real.exp (-(1 / 2 + t) * a) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (1 / Real.sqrt (2 * Real.pi)) * (1 / (a * Real.sqrt a)) * Real.exp (-a / 2) *
          (a * Real.exp (-t * a))
        = (1 / Real.sqrt (2 * Real.pi)) * (a / (a * Real.sqrt a)) *
            (Real.exp (-a / 2) * Real.exp (-t * a)) := by ring
      _ = (1 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt a) * Real.exp (-(1 / 2 + t) * a) := by
          rw [hexp, div_mul_eq_div_div, div_self ha.ne']
  have hstep1 :
      ∫ a in Set.Ioi (0 : ℝ),
        (1 / Real.sqrt (2 * Real.pi)) * (1 / (a * Real.sqrt a)) *
          Real.exp (-a / 2) * (1 - Real.exp (-s * a)) =
      ∫ a in Set.Ioi (0 : ℝ), ∫ t in Set.Ioc (0 : ℝ) s, G a t :=
    setIntegral_congr_fun measurableSet_Ioi fun a ha => hinner a (mem_Ioi.mp ha)
  rw [hstep1]
  -- Joint integrability on `(volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 0 s))`.
  have hG_int : Integrable (Function.uncurry G)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc (0 : ℝ) s))) := by
    have hdom1 : Integrable (fun a : ℝ =>
        (1 / Real.sqrt (2 * Real.pi)) * ((1 / Real.sqrt a) * Real.exp (-(1 / 2 : ℝ) * a)))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (integrableOn_inv_sqrt_mul_exp (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
    have hdom2 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioc (0 : ℝ) s)) :=
      integrableOn_const (by simp)
    have hdom : Integrable (fun p : ℝ × ℝ =>
        ((1 / Real.sqrt (2 * Real.pi)) * ((1 / Real.sqrt p.1) * Real.exp (-(1 / 2 : ℝ) * p.1))) * 1)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc (0 : ℝ) s))) :=
      hdom1.mul_prod hdom2
    refine hdom.mono' ?_ ?_
    · have hmeas : Measurable (Function.uncurry G) := by
        unfold Function.uncurry G
        exact ((measurable_const.mul (measurable_const.div (Real.continuous_sqrt.measurable.comp measurable_fst))).mul
          (Real.measurable_exp.comp (((measurable_const.add measurable_snd).neg).mul measurable_fst)))
      exact hmeas.aestronglyMeasurable
    · rw [Measure.prod_restrict]
      refine ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioc) fun ⟨a, t⟩ hp => ?_
      have ha0 : 0 < a := mem_Ioi.mp hp.1
      have ht0 : 0 < t := hp.2.1
      dsimp only [Function.uncurry, G]
      rw [Real.norm_of_nonneg (by positivity), mul_one]
      have hexp_le : Real.exp (-(1 / 2 + t) * a) ≤ Real.exp (-(1 / 2 : ℝ) * a) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc (1 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt a) * Real.exp (-(1 / 2 + t) * a)
          = (1 / Real.sqrt (2 * Real.pi)) * ((1 / Real.sqrt a) * Real.exp (-(1 / 2 + t) * a)) := by ring
        _ ≤ (1 / Real.sqrt (2 * Real.pi)) * ((1 / Real.sqrt a) * Real.exp (-(1 / 2 : ℝ) * a)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by positivity)
  rw [integral_integral_swap hG_int]
  -- Evaluate inner `a`-integral for `t ∈ Ioc 0 s`.
  have houter_eq : ∫ t in Set.Ioc (0 : ℝ) s, ∫ a in Set.Ioi (0 : ℝ), G a t =
      ∫ t in Set.Ioc (0 : ℝ) s, 1 / Real.sqrt (1 + 2 * t) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have ht0 : 0 < t := ht.1
    have hc : 0 < (1 / 2 : ℝ) + t := by linarith
    have hrew : (fun a : ℝ => G a t) = fun a : ℝ =>
        (1 / Real.sqrt (2 * Real.pi)) * ((1 / Real.sqrt a) * Real.exp (-(1 / 2 + t) * a)) := by
      funext a; dsimp only [G]; ring
    rw [hrew, integral_const_mul, integral_inv_sqrt_mul_exp hc]
    have h12 : 1 + 2 * t = 2 * (1 / 2 + t) := by ring
    rw [h12, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div Real.pi_pos.le,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have hc' : Real.sqrt (1 / 2 + t) ≠ 0 := by positivity
    field_simp [hpi, h2, hc']
  rw [houter_eq, ← intervalIntegral.integral_of_le hs]
  -- Evaluate outer `t`-integral by FTC.
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt (fun x : ℝ => Real.sqrt (1 + 2 * x)) (1 / Real.sqrt (1 + 2 * t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hs] at ht
    have hpos : 0 < 1 + 2 * t := by linarith [ht.1]
    have h1 : HasDerivAt (fun x : ℝ => 1 + 2 * x) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_add 1
    have h2 := h1.sqrt hpos.ne'
    convert h2 using 1
    have hsq : Real.sqrt (1 + 2 * t) ≠ 0 := by positivity
    field_simp [hsq]
  have hint : IntervalIntegrable (fun t : ℝ => 1 / Real.sqrt (1 + 2 * t)) volume (0 : ℝ) s := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hs]
    refine ContinuousOn.div continuousOn_const
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
      fun t ht => ?_
    have : 0 < 1 + 2 * t := by linarith [ht.1]
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  unfold phiSFP
  simp

/-! ### Part C: Continuum Limit of `sfpFiniteYield` (`Theorem 6`, conjunct 2) -/

private lemma tendsto_one_sub_pow_exp {x : ℕ → ℝ} {m : ℕ → ℕ} {L : ℝ}
    (hx0 : ∀ᶠ n in atTop, 0 ≤ x n)
    (hx_zero : Tendsto x atTop (nhds 0))
    (hmx : Tendsto (fun n => (m n : ℝ) * x n) atTop (nhds L)) :
    Tendsto (fun n => (1 - x n) ^ (m n)) atTop (nhds (Real.exp (-L))) := by
  have hx_half : ∀ᶠ n in atTop, x n ≤ 1 / 2 :=
    hx_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hlog_lim : Tendsto (fun n => (m n : ℝ) * Real.log (1 - x n)) atTop (nhds (-L)) := by
    have hlo : Tendsto (fun n => -((m n : ℝ) * x n) - ((m n : ℝ) * x n) * x n) atTop (nhds (-L)) := by
      have h := hmx.neg.sub (hmx.mul hx_zero)
      simpa using h
    have hhi : Tendsto (fun n => -((m n : ℝ) * x n)) atTop (nhds (-L)) := hmx.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hx0, hx_half] with n h0 hhalf
      have hge := log_one_sub_add_ge h0 hhalf
      have hge' : -x n - (x n) ^ 2 ≤ Real.log (1 - x n) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hge' (Nat.cast_nonneg (m n))
      linarith [show (m n : ℝ) * (-x n - (x n) ^ 2) = -((m n : ℝ) * x n) - ((m n : ℝ) * x n) * x n by ring]
    · filter_upwards [hx0, hx_half] with n h0 hhalf
      have hle := log_one_sub_add_le h0 (by linarith)
      have hle' : Real.log (1 - x n) ≤ -x n := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hle' (Nat.cast_nonneg (m n))
      linarith [show (m n : ℝ) * (-x n) = -((m n : ℝ) * x n) by ring]
  have hexp := (Real.continuous_exp.tendsto (-L)).comp hlog_lim
  refine hexp.congr' ?_
  filter_upwards [hx_half] with n hhalf
  have hpos : 0 < 1 - x n := by linarith
  simp only [Function.comp_apply]
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpos, mul_comm]

private lemma one_sub_pow_le_mul_of_unit {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1 - (1 - x) ^ m ≤ (m : ℝ) * x := by
  have h := one_add_mul_le_pow (a := -x) (by linarith) m
  have hrew : 1 + (-x) = 1 - x := by ring
  rw [hrew] at h
  linarith

private lemma nat_ceil_div_eq_iff {a h : ℝ} (hh : 0 < h) {k : ℕ} (hk : 1 ≤ k) :
    (a ∈ Set.Ioc (((k - 1 : ℕ) : ℝ) * h) ((k : ℝ) * h)) ↔ Nat.ceil (a / h) = k := by
  have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk]; simp
  rw [Set.mem_Ioc, hsub]
  constructor
  · rintro ⟨hlo, hhi⟩
    have h1 : (k : ℝ) - 1 < a / h := by
      rw [lt_div_iff₀ hh]; exact hlo
    have h2 : a / h ≤ (k : ℝ) := by
      rw [div_le_iff₀ hh]; exact hhi
    have hle : Nat.ceil (a / h) ≤ k := Nat.ceil_le.mpr h2
    have hge : k ≤ Nat.ceil (a / h) := by
      by_contra hlt
      have hlt' : Nat.ceil (a / h) ≤ k - 1 := by omega
      have hcast : ((Nat.ceil (a / h) : ℕ) : ℝ) ≤ (k : ℝ) - 1 := by
        rw [← hsub]; exact_mod_cast hlt'
      have := Nat.le_ceil (a / h)
      linarith
    omega
  · intro heq
    have hle : a / h ≤ (k : ℝ) := by
      rw [← heq]; exact Nat.le_ceil (a / h)
    have hgt : (k : ℝ) - 1 < a / h := by
      have hk_pos : 0 < Nat.ceil (a / h) := by omega
      have hlt := Nat.lt_ceil.mp (show k - 1 < Nat.ceil (a / h) by omega)
      rwa [hsub] at hlt
    exact ⟨(lt_div_iff₀ hh).mp hgt, (div_le_iff₀ hh).mp hle⟩

private lemma tendsto_ceil_mul_self {a : ℝ} (ha : 0 < a) {h : ℕ → ℝ}
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (nhds 0)) :
    Tendsto (fun n => ((Nat.ceil (a / h n) : ℕ) : ℝ) * h n) atTop (nhds a) := by
  have hlo : Tendsto (fun _ : ℕ => a) atTop (nhds a) := tendsto_const_nhds
  have hhi : Tendsto (fun n => a + h n) atTop (nhds a) := by
    simpa using tendsto_const_nhds.add hh_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hh_pos] with n hn
    have h1 := Nat.le_ceil (a / h n)
    exact (div_le_iff₀ hn).mp h1
  · filter_upwards [hh_pos] with n hn
    have h1 := Nat.ceil_lt_add_one (div_nonneg ha.le hn.le)
    have h2 := (mul_lt_mul_of_pos_right h1 hn).le
    have h3 : (a / h n + 1) * h n = a + h n := by field_simp [hn.ne']
    linarith

private lemma integral_sfp_limit_kernel (c₁ β : ℝ) (hc₁ : 0 < c₁) (hβ : 1 ≤ β) :
    ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
      (c₁ ^ 2 / 2) *
        ((1 / (2 * Real.pi)) * (1 / (p.1 * Real.sqrt p.1)) * (1 / (p.2 * Real.sqrt p.2)) *
          Real.exp (-(p.1 + p.2) / 2)) *
        ((1 - Real.exp (-p.1 / c₁ ^ 2)) * (1 - Real.exp (-β * p.2 / c₁ ^ 2)) +
         (1 - Real.exp (-β * p.1 / c₁ ^ 2)) * (1 - Real.exp (-p.2 / c₁ ^ 2)) -
         (1 - Real.exp (-p.1 / c₁ ^ 2)) * (1 - Real.exp (-p.2 / c₁ ^ 2)))
      ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) =
    sfpDistYield c₁ β := by
  let g (s : ℝ) (a : ℝ) : ℝ :=
    (1 / Real.sqrt (2 * Real.pi)) * (1 / (a * Real.sqrt a)) *
      Real.exp (-a / 2) * (1 - Real.exp (-s * a))
  have hs1 : (0 : ℝ) ≤ 1 / c₁ ^ 2 := by positivity
  have hs2 : (0 : ℝ) ≤ β / c₁ ^ 2 := by positivity
  have hg1 : IntegrableOn (g (1 / c₁ ^ 2)) (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_borel_one_sub_exp hs1
  have hg2 : IntegrableOn (g (β / c₁ ^ 2)) (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_borel_one_sub_exp hs2
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  have hcongr : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
      (c₁ ^ 2 / 2) *
        ((1 / (2 * Real.pi)) * (1 / (p.1 * Real.sqrt p.1)) * (1 / (p.2 * Real.sqrt p.2)) *
          Real.exp (-(p.1 + p.2) / 2)) *
        ((1 - Real.exp (-p.1 / c₁ ^ 2)) * (1 - Real.exp (-β * p.2 / c₁ ^ 2)) +
         (1 - Real.exp (-β * p.1 / c₁ ^ 2)) * (1 - Real.exp (-p.2 / c₁ ^ 2)) -
         (1 - Real.exp (-p.1 / c₁ ^ 2)) * (1 - Real.exp (-p.2 / c₁ ^ 2))) =
      (c₁ ^ 2 / 2) *
        ((g (1 / c₁ ^ 2) p.1 * g (β / c₁ ^ 2) p.2 + g (β / c₁ ^ 2) p.1 * g (1 / c₁ ^ 2) p.2) -
          g (1 / c₁ ^ 2) p.1 * g (1 / c₁ ^ 2) p.2) := by
    intro ⟨a, b⟩ _
    dsimp only [g]
    have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt (by positivity)
    have hexp : Real.exp (-(a + b) / 2) = Real.exp (-a / 2) * Real.exp (-b / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have ha1 : -a / c₁ ^ 2 = -(1 / c₁ ^ 2) * a := by ring
    have hb1 : -b / c₁ ^ 2 = -(1 / c₁ ^ 2) * b := by ring
    have ha2 : -β * a / c₁ ^ 2 = -(β / c₁ ^ 2) * a := by ring
    have hb2 : -β * b / c₁ ^ 2 = -(β / c₁ ^ 2) * b := by ring
    rw [hexp, ha1, hb1, ha2, hb2]
    have hinv : (1 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt (2 * Real.pi)) = 1 / (2 * Real.pi) := by
      rw [one_div_mul_one_div, hsq]
    have h1 : (1 / Real.sqrt (2 * Real.pi)) * (1 / (a * Real.sqrt a)) * Real.exp (-a / 2) *
          ((1 / Real.sqrt (2 * Real.pi)) * (1 / (b * Real.sqrt b)) * Real.exp (-b / 2)) =
        (1 / (2 * Real.pi)) * (1 / (a * Real.sqrt a)) * (1 / (b * Real.sqrt b)) *
          (Real.exp (-a / 2) * Real.exp (-b / 2)) := by
      calc _ = ((1 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt (2 * Real.pi))) *
              (1 / (a * Real.sqrt a)) * (1 / (b * Real.sqrt b)) *
              (Real.exp (-a / 2) * Real.exp (-b / 2)) := by ring
        _ = _ := by rw [hinv]
    linear_combination
      ((c₁ ^ 2 / 2) *
        ((1 - Real.exp (-(1 / c₁ ^ 2) * a)) * (1 - Real.exp (-(β / c₁ ^ 2) * b)) +
         (1 - Real.exp (-(β / c₁ ^ 2) * a)) * (1 - Real.exp (-(1 / c₁ ^ 2) * b)) -
         (1 - Real.exp (-(1 / c₁ ^ 2) * a)) * (1 - Real.exp (-(1 / c₁ ^ 2) * b)))) * (-h1)
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) hcongr,
    integral_const_mul]
  have hp12 : IntegrableOn (fun p : ℝ × ℝ => g (1 / c₁ ^ 2) p.1 * g (β / c₁ ^ 2) p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) μ := by
    rw [IntegrableOn, ← Measure.prod_restrict]; exact hg1.mul_prod hg2
  have hp21 : IntegrableOn (fun p : ℝ × ℝ => g (β / c₁ ^ 2) p.1 * g (1 / c₁ ^ 2) p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) μ := by
    rw [IntegrableOn, ← Measure.prod_restrict]; exact hg2.mul_prod hg1
  have hp11 : IntegrableOn (fun p : ℝ × ℝ => g (1 / c₁ ^ 2) p.1 * g (1 / c₁ ^ 2) p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) μ := by
    rw [IntegrableOn, ← Measure.prod_restrict]; exact hg1.mul_prod hg1
  have hp_add : IntegrableOn (fun p : ℝ × ℝ =>
      g (1 / c₁ ^ 2) p.1 * g (β / c₁ ^ 2) p.2 + g (β / c₁ ^ 2) p.1 * g (1 / c₁ ^ 2) p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) μ := hp12.add hp21
  change (c₁ ^ 2 / 2) * ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
    ((g (1 / c₁ ^ 2) p.1 * g (β / c₁ ^ 2) p.2 + g (β / c₁ ^ 2) p.1 * g (1 / c₁ ^ 2) p.2) -
      g (1 / c₁ ^ 2) p.1 * g (1 / c₁ ^ 2) p.2) ∂μ = sfpDistYield c₁ β
  rw [integral_sub hp_add hp11, integral_add hp12 hp21,
    setIntegral_prod_mul, setIntegral_prod_mul, setIntegral_prod_mul,
    integral_borel_phiSFP hs1, integral_borel_phiSFP hs2]
  unfold sfpDistYield
  ring

private lemma tendsto_atTop_mul_pos {f g : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop (nhds c)) :
    Tendsto (fun n => f n * g n) atTop atTop := by
  have h1 : Tendsto (fun n => f n * (c / 2)) atTop atTop :=
    hf.atTop_mul_const (half_pos hc)
  have hf_nn : ∀ᶠ n in atTop, 0 ≤ f n := hf.eventually (Ici_mem_atTop 0)
  have hg_gt : ∀ᶠ n in atTop, c / 2 ≤ g n :=
    (hg.eventually (Ioi_mem_nhds (half_lt_self hc))).mono fun _ h => h.le
  refine tendsto_atTop_mono' atTop ?_ h1
  filter_upwards [hf_nn, hg_gt] with n hfn hgn
  exact mul_le_mul_of_nonneg_left hgn hfn

private lemma sfp_pointwise_limit (c₁ β : ℝ) (N d w K₂ : ℕ → ℕ)
    (_hc₁_pos : 0 < c₁)
    (hθ_zero : Tendsto (fun n => (d n : ℝ) / (N n : ℝ)) atTop (nhds 0))
    (hregime : ∀ᶠ n in atTop,
      1 ≤ w n ∧ 1 ≤ d n ∧ 4 * d n ≤ N n ∧ 8 ≤ N n ∧ 0 < ((d n : ℝ) / (N n : ℝ)) ^ 2)
    (hP_lim : Tendsto (fun n => ((N n : ℝ) / (2 * (w n : ℝ))) * ((d n : ℝ) / (N n : ℝ)) ^ 2)
      atTop (nhds (c₁ ^ 2 / 2)))
    (hA_lim : Tendsto (fun n => (w n : ℝ) / ((N n : ℝ) * ((d n : ℝ) / (N n : ℝ)) ^ 2))
      atTop (nhds (1 / c₁ ^ 2)))
    (hB_lim : Tendsto (fun n => ((w n + K₂ n : ℕ) : ℝ) / ((N n : ℝ) * ((d n : ℝ) / (N n : ℝ)) ^ 2))
      atTop (nhds (β / c₁ ^ 2)))
    (hK2_lim : Tendsto (fun n => (K₂ n : ℝ) / ((N n : ℝ) * ((d n : ℝ) / (N n : ℝ)) ^ 2))
      atTop (nhds ((β - 1) / c₁ ^ 2)))
    (hNh_top : Tendsto (fun n => (N n : ℝ) * ((d n : ℝ) / (N n : ℝ)) ^ 2) atTop atTop)
    {a b : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) :
    let h : ℕ → ℝ := fun n => ((d n : ℝ) / (N n : ℝ)) ^ 2
    let k₁ : ℕ → ℕ := fun n => Nat.ceil (a / h n)
    let k₂ : ℕ → ℕ := fun n => Nat.ceil (b / h n)
    (∀ᶠ n in atTop,
      1 ≤ k₁ n ∧ 1 ≤ k₂ n ∧ k₁ n ≤ N n - d n - 1 ∧ k₂ n ≤ N n - d n - 1 ∧
      k₁ n + k₂ n ≤ (N n - d n) / 2) ∧
    Tendsto (fun n =>
      ((N n : ℝ) / (2 * (w n : ℝ))) * h n *
        (jointTreeProb (N n) (d n) (k₁ n) (k₂ n) / (h n) ^ 3) *
        sfpTreeHitProb (N n) (w n) (K₂ n) (k₁ n) (k₂ n)) atTop
      (nhds ((c₁ ^ 2 / 2) *
        ((1 / (2 * Real.pi)) * (1 / (a * Real.sqrt a)) * (1 / (b * Real.sqrt b)) *
          Real.exp (-(a + b) / 2)) *
        ((1 - Real.exp (-a / c₁ ^ 2)) * (1 - Real.exp (-β * b / c₁ ^ 2)) +
         (1 - Real.exp (-β * a / c₁ ^ 2)) * (1 - Real.exp (-b / c₁ ^ 2)) -
         (1 - Real.exp (-a / c₁ ^ 2)) * (1 - Real.exp (-b / c₁ ^ 2))))) := by
  intro h k₁ k₂
  let θ : ℕ → ℝ := fun n => (d n : ℝ) / (N n : ℝ)
  have hh_zero : Tendsto h atTop (nhds 0) := by simpa [h] using hθ_zero.pow 2
  have hh_pos : ∀ᶠ n in atTop, 0 < h n := hregime.mono fun _ hr => hr.2.2.2.2
  have hkh1_lim : Tendsto (fun n => (k₁ n : ℝ) * h n) atTop (nhds a) :=
    tendsto_ceil_mul_self ha0 hh_pos hh_zero
  have hkh2_lim : Tendsto (fun n => (k₂ n : ℝ) * h n) atTop (nhds b) :=
    tendsto_ceil_mul_self hb0 hh_pos hh_zero
  have hk1_top : Tendsto k₁ atTop atTop := by
    have hdiv : Tendsto (fun n => a / h n) atTop atTop := by
      have hinv : Tendsto (fun n => (h n)⁻¹) atTop atTop :=
        tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          hh_zero (hh_pos.mono fun _ hn => hn))
      have hmul := hinv.const_mul_atTop ha0
      exact hmul.congr fun n => by rw [div_eq_mul_inv]
    exact tendsto_atTop.mpr fun B => (tendsto_atTop.mp hdiv (B : ℝ)).mono fun n hn =>
      Nat.le_ceil _ |> fun hc => by exact_mod_cast le_trans hn hc
  have hk2_top : Tendsto k₂ atTop atTop := by
    have hdiv : Tendsto (fun n => b / h n) atTop atTop := by
      have hinv : Tendsto (fun n => (h n)⁻¹) atTop atTop :=
        tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          hh_zero (hh_pos.mono fun _ hn => hn))
      have hmul := hinv.const_mul_atTop hb0
      exact hmul.congr fun n => by rw [div_eq_mul_inv]
    exact tendsto_atTop.mpr fun B => (tendsto_atTop.mp hdiv (B : ℝ)).mono fun n hn =>
      Nat.le_ceil _ |> fun hc => by exact_mod_cast le_trans hn hc
  have hk1N_zero : Tendsto (fun n => (k₁ n : ℝ) / (N n : ℝ)) atTop (nhds 0) := by
    have hinv : Tendsto (fun n => ((N n : ℝ) * h n)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hNh_top
    have hmul := hkh1_lim.mul hinv
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [hregime] with n ⟨_, _, _, hN8, hhpos⟩
    have hNne : (N n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hhne : h n ≠ 0 := hhpos.ne'
    field_simp [hNne, hhne]
  have hk2N_zero : Tendsto (fun n => (k₂ n : ℝ) / (N n : ℝ)) atTop (nhds 0) := by
    have hinv : Tendsto (fun n => ((N n : ℝ) * h n)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hNh_top
    have hmul := hkh2_lim.mul hinv
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [hregime] with n ⟨_, _, _, hN8, hhpos⟩
    have hNne : (N n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hhne : h n ≠ 0 := hhpos.ne'
    field_simp [hNne, hhne]
  have hu_zero : Tendsto (fun n => ((k₁ n + k₂ n : ℕ) : ℝ) / (N n : ℝ)) atTop (nhds 0) := by
    have hadd := hk1N_zero.add hk2N_zero
    rw [add_zero] at hadd
    exact hadd.congr fun n => by push_cast; ring
  have hmem_ev : ∀ᶠ n in atTop,
      1 ≤ k₁ n ∧ 1 ≤ k₂ n ∧ k₁ n ≤ N n - d n - 1 ∧ k₂ n ≤ N n - d n - 1 ∧
      k₁ n + k₂ n ≤ (N n - d n) / 2 := by
    have hu_lt : ∀ᶠ n in atTop, ((k₁ n + k₂ n : ℕ) : ℝ) / (N n : ℝ) < 1 / 4 :=
      hu_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    filter_upwards [hregime, hu_lt] with n ⟨_, hd1, hd4, hN8, hhpos⟩ hult
    have hk1_1 : 1 ≤ k₁ n := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos ha0 hhpos)).ne'
    have hk2_1 : 1 ≤ k₂ n := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hb0 hhpos)).ne'
    have hNpos : (0 : ℝ) < (N n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h4s : 4 * (k₁ n + k₂ n) < N n := by
      have h1 := (div_lt_iff₀ hNpos).mp hult
      have h2 : ((4 * (k₁ n + k₂ n) : ℕ) : ℝ) < (N n : ℝ) := by
        push_cast at h1 ⊢; linarith
      exact_mod_cast h2
    exact ⟨hk1_1, hk2_1, by omega, by omega, by omega⟩
  refine ⟨hmem_ev, ?_⟩
  have hbw1_lim : Tendsto (fun n => borelWeight (k₁ n) / (h n * Real.sqrt (h n))) atTop
      (nhds ((1 / Real.sqrt (2 * Real.pi)) * (1 / (a * Real.sqrt a)))) := by
    have hst : Tendsto (fun n => Stirling.stirlingSeq (k₁ n)) atTop (nhds (Real.sqrt Real.pi)) :=
      Stirling.tendsto_stirlingSeq_sqrt_pi.comp hk1_top
    have hden : Tendsto (fun n => Real.sqrt 2 * Stirling.stirlingSeq (k₁ n) *
        (((k₁ n : ℝ) * h n) * Real.sqrt ((k₁ n : ℝ) * h n))) atTop
        (nhds (Real.sqrt 2 * Real.sqrt Real.pi * (a * Real.sqrt a))) :=
      (tendsto_const_nhds.mul hst).mul (hkh1_lim.mul ((Real.continuous_sqrt.tendsto a).comp hkh1_lim))
    have hinv := (tendsto_const_nhds (x := (1 : ℝ))).div hden (by positivity)
    have hrhs : (1 : ℝ) / (Real.sqrt 2 * Real.sqrt Real.pi * (a * Real.sqrt a)) =
        (1 / Real.sqrt (2 * Real.pi)) * (1 / (a * Real.sqrt a)) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [hrhs] at hinv
    refine hinv.congr' ?_
    filter_upwards [hregime, hmem_ev] with n ⟨_, _, _, _, hhpos⟩ ⟨hk1_1, _, _, _, _⟩
    dsimp only [Pi.div_apply]
    rw [borelWeight_eq_stirling hk1_1, Real.sqrt_mul (Nat.cast_nonneg _)]
    have hstne : Stirling.stirlingSeq (k₁ n) ≠ 0 := by
      have h1 : k₁ n = (k₁ n - 1) + 1 := by omega
      rw [h1]; exact (Stirling.stirlingSeq'_pos _).ne'
    have h2ne : Real.sqrt 2 ≠ 0 := by positivity
    have hk1ne : (k₁ n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsqk1ne : Real.sqrt (k₁ n : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (k₁ n : ℝ) := Nat.cast_pos.mpr (by omega); positivity
    have hhne : h n ≠ 0 := hhpos.ne'
    have hsqhne : Real.sqrt (h n) ≠ 0 := by positivity
    field_simp [hstne, h2ne, hk1ne, hsqk1ne, hhne, hsqhne]
  have hbw2_lim : Tendsto (fun n => borelWeight (k₂ n) / (h n * Real.sqrt (h n))) atTop
      (nhds ((1 / Real.sqrt (2 * Real.pi)) * (1 / (b * Real.sqrt b)))) := by
    have hst : Tendsto (fun n => Stirling.stirlingSeq (k₂ n)) atTop (nhds (Real.sqrt Real.pi)) :=
      Stirling.tendsto_stirlingSeq_sqrt_pi.comp hk2_top
    have hden : Tendsto (fun n => Real.sqrt 2 * Stirling.stirlingSeq (k₂ n) *
        (((k₂ n : ℝ) * h n) * Real.sqrt ((k₂ n : ℝ) * h n))) atTop
        (nhds (Real.sqrt 2 * Real.sqrt Real.pi * (b * Real.sqrt b))) :=
      (tendsto_const_nhds.mul hst).mul (hkh2_lim.mul ((Real.continuous_sqrt.tendsto b).comp hkh2_lim))
    have hinv := (tendsto_const_nhds (x := (1 : ℝ))).div hden (by positivity)
    have hrhs : (1 : ℝ) / (Real.sqrt 2 * Real.sqrt Real.pi * (b * Real.sqrt b)) =
        (1 / Real.sqrt (2 * Real.pi)) * (1 / (b * Real.sqrt b)) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [hrhs] at hinv
    refine hinv.congr' ?_
    filter_upwards [hregime, hmem_ev] with n ⟨_, _, _, _, hhpos⟩ ⟨_, hk2_1, _, _, _⟩
    dsimp only [Pi.div_apply]
    rw [borelWeight_eq_stirling hk2_1, Real.sqrt_mul (Nat.cast_nonneg _)]
    have hstne : Stirling.stirlingSeq (k₂ n) ≠ 0 := by
      have h1 : k₂ n = (k₂ n - 1) + 1 := by omega
      rw [h1]; exact (Stirling.stirlingSeq'_pos _).ne'
    have h2ne : Real.sqrt 2 ≠ 0 := by positivity
    have hk2ne : (k₂ n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsqk2ne : Real.sqrt (k₂ n : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (k₂ n : ℝ) := Nat.cast_pos.mpr (by omega); positivity
    have hhne : h n ≠ 0 := hhpos.ne'
    have hsqhne : Real.sqrt (h n) ≠ 0 := by positivity
    field_simp [hstne, h2ne, hk2ne, hsqk2ne, hhne, hsqhne]
  have htk_lim : Tendsto (fun n => tailKernel (N n) (d n) (k₁ n + k₂ n)) atTop
      (nhds (Real.exp (-(a + b) / 2))) := by
    have hN_top : Tendsto (fun n => (N n : ℝ)) atTop atTop := by
      have hθ_pos : ∀ᶠ n in atTop, θ n ∈ Set.Ioi (0 : ℝ) := by
        filter_upwards [hregime] with n ⟨_, hd1, _, hN8, _⟩
        exact Set.mem_Ioi.mpr (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
      have hinv : Tendsto (fun n => (θ n)⁻¹) atTop atTop :=
        tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          hθ_zero hθ_pos)
      refine tendsto_atTop_mono' atTop ?_ hinv
      filter_upwards [hregime] with n ⟨_, hd1, _, hN8, _⟩
      dsimp only [θ]
      rw [inv_div]
      have hd1r : (1 : ℝ) ≤ (d n : ℝ) := by exact_mod_cast hd1
      exact div_le_self (Nat.cast_nonneg _) hd1r
    have hM_ratio : Tendsto (fun n => ((N n - d n : ℕ) : ℝ) / (N n : ℝ)) atTop (nhds 1) := by
      have h1 : Tendsto (fun n => 1 - θ n) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub hθ_zero
      refine h1.congr' ?_
      filter_upwards [hregime] with n ⟨_, _, hd4, hN8, _⟩
      rw [Nat.cast_sub (by omega)]
      dsimp only [θ]; field_simp [Nat.cast_ne_zero.mpr (show N n ≠ 0 by omega)]
    have hM1_ratio : Tendsto (fun n => ((N n - d n - 1 : ℕ) : ℝ) / (N n : ℝ)) atTop (nhds 1) := by
      have h1 : Tendsto (fun n => ((N n - d n : ℕ) : ℝ) / (N n : ℝ) - (N n : ℝ)⁻¹) atTop (nhds 1) := by
        simpa using hM_ratio.sub (tendsto_inv_atTop_zero.comp hN_top)
      refine h1.congr' ?_
      filter_upwards [hregime] with n ⟨_, _, hd4, hN8, _⟩
      rw [Nat.cast_sub (show 1 ≤ N n - d n by omega), Nat.cast_one]
      field_simp [Nat.cast_ne_zero.mpr (show N n ≠ 0 by omega)]
    have hm_ratio : Tendsto (fun n => ((N n - d n - (k₁ n + k₂ n) : ℕ) : ℝ) / (N n : ℝ))
        atTop (nhds 1) := by
      have h1 : Tendsto (fun n => ((N n - d n : ℕ) : ℝ) / (N n : ℝ) -
          ((k₁ n + k₂ n : ℕ) : ℝ) / (N n : ℝ)) atTop (nhds 1) := by
        simpa using hM_ratio.sub hu_zero
      refine h1.congr' ?_
      filter_upwards [hregime, hmem_ev] with n ⟨_, _, hd4, hN8, _⟩ ⟨_, _, _, _, hmain⟩
      rw [Nat.cast_sub (show k₁ n + k₂ n ≤ N n - d n by omega), sub_div]
    have hM_top : Tendsto (fun n => N n - d n) atTop atTop := by
      have h1 := tendsto_atTop_mul_pos (by norm_num : (0 : ℝ) < 1) hN_top hM_ratio
      have h2 : Tendsto (fun n => ((N n - d n : ℕ) : ℝ)) atTop atTop := by
        refine h1.congr' ?_
        filter_upwards [hregime] with n ⟨_, _, _, hN8, _⟩
        field_simp [Nat.cast_ne_zero.mpr (show N n ≠ 0 by omega)]
      exact tendsto_atTop.mpr fun B => (tendsto_atTop.mp h2 (B : ℝ)).mono fun n hn => by exact_mod_cast hn
    have hm_top : Tendsto (fun n => N n - d n - (k₁ n + k₂ n)) atTop atTop := by
      have h1 := tendsto_atTop_mul_pos (by norm_num : (0 : ℝ) < 1) hN_top hm_ratio
      have h2 : Tendsto (fun n => ((N n - d n - (k₁ n + k₂ n) : ℕ) : ℝ)) atTop atTop := by
        refine h1.congr' ?_
        filter_upwards [hregime] with n ⟨_, _, _, hN8, _⟩
        field_simp [Nat.cast_ne_zero.mpr (show N n ≠ 0 by omega)]
      exact tendsto_atTop.mpr fun B => (tendsto_atTop.mp h2 (B : ℝ)).mono fun n hn => by exact_mod_cast hn
    have hfac1 : Tendsto (fun n => (N n : ℝ) ^ 2 / (((N n - d n : ℕ) : ℝ) * ((N n - d n - 1 : ℕ) : ℝ)))
        atTop (nhds 1) := by
      have hprod := hM_ratio.mul hM1_ratio
      rw [mul_one] at hprod
      have h1 : Tendsto (fun n => (1 : ℝ) / ((((N n - d n : ℕ) : ℝ) / (N n : ℝ)) *
          (((N n - d n - 1 : ℕ) : ℝ) / (N n : ℝ)))) atTop (nhds (1 / 1)) :=
        tendsto_const_nhds.div hprod (by norm_num)
      rw [div_one] at h1
      refine h1.congr' ?_
      filter_upwards [hregime] with n ⟨_, _, hd4, hN8, _⟩
      have hNne : (N n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hMne : ((N n - d n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hM1ne : ((N n - d n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hNne, hMne, hM1ne]
    have hfac2 : Tendsto (fun n => Stirling.stirlingSeq (N n - d n) /
        Stirling.stirlingSeq (N n - d n - (k₁ n + k₂ n))) atTop (nhds 1) := by
      have h1 : Tendsto (fun n => Stirling.stirlingSeq (N n - d n)) atTop (nhds (Real.sqrt Real.pi)) :=
        Stirling.tendsto_stirlingSeq_sqrt_pi.comp hM_top
      have h2 : Tendsto (fun n => Stirling.stirlingSeq (N n - d n - (k₁ n + k₂ n))) atTop
          (nhds (Real.sqrt Real.pi)) :=
        Stirling.tendsto_stirlingSeq_sqrt_pi.comp hm_top
      have hd := h1.div h2 (by positivity)
      rwa [div_self (by positivity : Real.sqrt Real.pi ≠ 0)] at hd
    have hfac3 : Tendsto (fun n => Real.sqrt (((N n - d n : ℕ) : ℝ) /
        ((N n - d n - (k₁ n + k₂ n) : ℕ) : ℝ))) atTop (nhds 1) := by
      have hdiv : Tendsto (fun n => (((N n - d n : ℕ) : ℝ) / (N n : ℝ)) /
          (((N n - d n - (k₁ n + k₂ n) : ℕ) : ℝ) / (N n : ℝ))) atTop (nhds (1 / 1)) :=
        hM_ratio.div hm_ratio (by norm_num)
      rw [div_one] at hdiv
      have hdiv' : Tendsto (fun n => ((N n - d n : ℕ) : ℝ) /
          ((N n - d n - (k₁ n + k₂ n) : ℕ) : ℝ)) atTop (nhds 1) := by
        refine hdiv.congr' ?_
        filter_upwards [hregime, hmem_ev] with n ⟨_, _, hd4, hN8, _⟩ ⟨_, _, _, _, hmain⟩
        have hNne : (N n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hmne : ((N n - d n - (k₁ n + k₂ n) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hNne, hmne]
      have hsq : Tendsto (fun n => Real.sqrt (((N n - d n : ℕ) : ℝ) /
          ((N n - d n - (k₁ n + k₂ n) : ℕ) : ℝ))) atTop (nhds (Real.sqrt 1)) :=
        (Real.continuous_sqrt.tendsto 1).comp hdiv'
      rwa [Real.sqrt_one] at hsq
    have hent_lim : Tendsto (fun n =>
        (N n : ℝ) * (sfpEntropy (θ n) (((k₁ n + k₂ n : ℕ) : ℝ) / (N n : ℝ)) - sfpEntropy (θ n) 0))
        atTop (nhds (-(a + b) / 2)) := by
      have hs_lim : Tendsto (fun n => ((k₁ n + k₂ n : ℕ) : ℝ) * h n) atTop (nhds (a + b)) :=
        (hkh1_lim.add hkh2_lim).congr fun n => by push_cast; ring
      have hhi : Tendsto (fun n => -(((k₁ n + k₂ n : ℕ) : ℝ) * h n) / 2) atTop (nhds (-(a + b) / 2)) :=
        hs_lim.neg.div_const 2
      have hcoeff_lim : Tendsto (fun n =>
          1 / (2 * (1 - ((k₁ n + k₂ n : ℕ) : ℝ) / (N n : ℝ)) ^ 2) +
          θ n / (1 - ((k₁ n + k₂ n : ℕ) : ℝ) / (N n : ℝ)) ^ 3) atTop (nhds (1 / 2)) := by
        have h1mu : Tendsto (fun n => 1 - ((k₁ n + k₂ n : ℕ) : ℝ) / (N n : ℝ)) atTop (nhds 1) := by
          simpa using tendsto_const_nhds.sub hu_zero
        have ht1 : Tendsto (fun n => (1 : ℝ) / (2 * (1 - ((k₁ n + k₂ n : ℕ) : ℝ) / (N n : ℝ)) ^ 2))
            atTop (nhds (1 / (2 * 1 ^ 2))) :=
          tendsto_const_nhds.div ((h1mu.pow 2).const_mul 2) (by norm_num)
        have ht2 : Tendsto (fun n => θ n / (1 - ((k₁ n + k₂ n : ℕ) : ℝ) / (N n : ℝ)) ^ 3)
            atTop (nhds (0 / 1 ^ 3)) :=
          hθ_zero.div (h1mu.pow 3) (by norm_num)
        have hsum := ht1.add ht2
        rwa [show (1 : ℝ) / (2 * 1 ^ 2) + 0 / 1 ^ 3 = 1 / 2 by norm_num] at hsum
      have hlo : Tendsto (fun n =>
          -(1 / (2 * (1 - ((k₁ n + k₂ n : ℕ) : ℝ) / (N n : ℝ)) ^ 2) +
            θ n / (1 - ((k₁ n + k₂ n : ℕ) : ℝ) / (N n : ℝ)) ^ 3) *
            (((k₁ n + k₂ n : ℕ) : ℝ) * h n)) atTop (nhds (-(a + b) / 2)) := by
        have hm := hcoeff_lim.neg.mul hs_lim
        rwa [show -(1 / 2 : ℝ) * (a + b) = -(a + b) / 2 by ring] at hm
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · have hu_half : ∀ᶠ n in atTop, ((k₁ n + k₂ n : ℕ) : ℝ) / (N n : ℝ) ≤ 1 / 2 :=
          hu_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
        filter_upwards [hregime, hu_half] with n ⟨_, hd1, hd4, hN8, _⟩ huhalf
        have hNpos : (0 : ℝ) < (N n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hθ0 : 0 < θ n := div_pos (Nat.cast_pos.mpr (by omega)) hNpos
        have hθ_le : θ n ≤ 1 / 4 := by
          dsimp only [θ]; rw [div_le_div_iff₀ hNpos (by norm_num)]
          exact_mod_cast (show d n * 4 ≤ 1 * N n by omega)
        have hx_le : θ n / (1 - ((k₁ n + k₂ n : ℕ) : ℝ) / (N n : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        have hge := sfpEntropy_sub_zero_ge hθ0 (by positivity) (by linarith) hx_le
        have hmul := mul_le_mul_of_nonneg_left hge hNpos.le
        refine le_trans (le_of_eq ?_) hmul
        dsimp only [h, θ]; field_simp [hNpos.ne']
      · filter_upwards [hregime, hmem_ev] with n ⟨_, hd1, hd4, hN8, _⟩ ⟨_, _, _, _, hmain⟩
        have hNpos : (0 : ℝ) < (N n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hθ0 : 0 < θ n := div_pos (Nat.cast_pos.mpr (by omega)) hNpos
        have hθ1 : θ n < 1 := by
          dsimp only [θ]; rw [div_lt_one hNpos]; exact_mod_cast (show d n < N n by omega)
        have hu_le : ((k₁ n + k₂ n : ℕ) : ℝ) / (N n : ℝ) ≤ 1 - θ n := by
          dsimp only [θ]
          rw [show 1 - (d n : ℝ) / (N n : ℝ) = ((N n - d n : ℕ) : ℝ) / (N n : ℝ) by
            rw [Nat.cast_sub (by omega)]; field_simp [hNpos.ne']]
          exact div_le_div_of_nonneg_right (by exact_mod_cast (show k₁ n + k₂ n ≤ N n - d n by omega)) hNpos.le
        have hle := sfpEntropy_sub_zero_le hθ0 hθ1 (by positivity) hu_le
        have hmul := mul_le_mul_of_nonneg_left hle hNpos.le
        refine le_trans hmul (le_of_eq ?_)
        dsimp only [h, θ]; field_simp [hNpos.ne']
    have hprod := ((hfac1.mul hfac2).mul hfac3).mul ((Real.continuous_exp.tendsto _).comp hent_lim)
    simp only [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hregime, hmem_ev] with n ⟨_, hd1, hd4, hN8, _⟩ ⟨hk1_1, hk2_1, _, _, hmain⟩
    exact (tailKernel_eq_stirling_entropy hd1 (by omega) (by omega) (by omega)).symm
  have hjtp_lim : Tendsto (fun n => jointTreeProb (N n) (d n) (k₁ n) (k₂ n) / (h n) ^ 3) atTop
      (nhds ((1 / (2 * Real.pi)) * (1 / (a * Real.sqrt a)) * (1 / (b * Real.sqrt b)) *
        Real.exp (-(a + b) / 2))) := by
    have hmul := (hbw1_lim.mul hbw2_lim).mul htk_lim
    have hrhs : ((1 / Real.sqrt (2 * Real.pi)) * (1 / (a * Real.sqrt a))) *
          ((1 / Real.sqrt (2 * Real.pi)) * (1 / (b * Real.sqrt b))) *
          Real.exp (-(a + b) / 2) =
        (1 / (2 * Real.pi)) * (1 / (a * Real.sqrt a)) * (1 / (b * Real.sqrt b)) *
          Real.exp (-(a + b) / 2) := by
      have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
        Real.mul_self_sqrt (by positivity)
      have hinv : (1 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt (2 * Real.pi)) = 1 / (2 * Real.pi) := by
        rw [one_div_mul_one_div, hsq]
      calc _ = ((1 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt (2 * Real.pi))) *
            (1 / (a * Real.sqrt a)) * (1 / (b * Real.sqrt b)) * Real.exp (-(a + b) / 2) := by ring
        _ = _ := by rw [hinv]
    rw [hrhs] at hmul
    refine hmul.congr' ?_
    filter_upwards [hregime, hmem_ev] with n ⟨_, _, hd4, hN8, hhpos⟩ ⟨hk1_1, hk2_1, _, _, hmain⟩
    rw [jointTreeProb_factored_eq (by omega) hk1_1 hk2_1 (by omega)]
    have hsq : (h n * Real.sqrt (h n)) * (h n * Real.sqrt (h n)) = (h n) ^ 3 := by
      calc _ = (h n) ^ 2 * (Real.sqrt (h n) * Real.sqrt (h n)) := by ring
        _ = (h n) ^ 2 * h n := by rw [Real.mul_self_sqrt hhpos.le]
        _ = (h n) ^ 3 := by ring
    calc borelWeight (k₁ n) / (h n * Real.sqrt (h n)) *
          (borelWeight (k₂ n) / (h n * Real.sqrt (h n))) *
          tailKernel (N n) (d n) (k₁ n + k₂ n)
        = borelWeight (k₁ n) * borelWeight (k₂ n) * tailKernel (N n) (d n) (k₁ n + k₂ n) /
            ((h n * Real.sqrt (h n)) * (h n * Real.sqrt (h n))) := by ring
      _ = _ := by rw [hsq]
  have hhit_lim : Tendsto (fun n => sfpTreeHitProb (N n) (w n) (K₂ n) (k₁ n) (k₂ n)) atTop
      (nhds ((1 - Real.exp (-a / c₁ ^ 2)) * (1 - Real.exp (-β * b / c₁ ^ 2)) +
             (1 - Real.exp (-β * a / c₁ ^ 2)) * (1 - Real.exp (-b / c₁ ^ 2)) -
             (1 - Real.exp (-a / c₁ ^ 2)) * (1 - Real.exp (-b / c₁ ^ 2)))) := by
    have hqa_wK : Tendsto (fun n => (1 - (k₁ n : ℝ) / (N n : ℝ)) ^ (w n + K₂ n)) atTop
        (nhds (Real.exp (-(β * a / c₁ ^ 2)))) := by
      refine tendsto_one_sub_pow_exp (Eventually.of_forall fun _ => by positivity) hk1N_zero ?_
      have hmul := hB_lim.mul hkh1_lim
      rw [show β / c₁ ^ 2 * a = β * a / c₁ ^ 2 by ring] at hmul
      refine hmul.congr' ?_
      filter_upwards [hregime] with n ⟨_, _, _, hN8, hhpos⟩
      have hNne : (N n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hhne : ((d n : ℝ) / (N n : ℝ)) ^ 2 ≠ 0 := hhpos.ne'
      dsimp only [h]; field_simp [hNne, hhne]
    have hqb_wK : Tendsto (fun n => (1 - (k₂ n : ℝ) / (N n : ℝ)) ^ (w n + K₂ n)) atTop
        (nhds (Real.exp (-(β * b / c₁ ^ 2)))) := by
      refine tendsto_one_sub_pow_exp (Eventually.of_forall fun _ => by positivity) hk2N_zero ?_
      have hmul := hB_lim.mul hkh2_lim
      rw [show β / c₁ ^ 2 * b = β * b / c₁ ^ 2 by ring] at hmul
      refine hmul.congr' ?_
      filter_upwards [hregime] with n ⟨_, _, _, hN8, hhpos⟩
      have hNne : (N n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hhne : ((d n : ℝ) / (N n : ℝ)) ^ 2 ≠ 0 := hhpos.ne'
      dsimp only [h]; field_simp [hNne, hhne]
    have hqab_w : Tendsto (fun n => (1 - ((k₁ n + k₂ n : ℕ) : ℝ) / (N n : ℝ)) ^ (w n)) atTop
        (nhds (Real.exp (-((a + b) / c₁ ^ 2)))) := by
      refine tendsto_one_sub_pow_exp (Eventually.of_forall fun _ => by positivity) hu_zero ?_
      have hmul := hA_lim.mul (hkh1_lim.add hkh2_lim)
      rw [show 1 / c₁ ^ 2 * (a + b) = (a + b) / c₁ ^ 2 by ring] at hmul
      refine hmul.congr' ?_
      filter_upwards [hregime] with n ⟨_, _, _, hN8, hhpos⟩
      have hNne : (N n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hhne : ((d n : ℝ) / (N n : ℝ)) ^ 2 ≠ 0 := hhpos.ne'
      dsimp only [h]; push_cast; field_simp [hNne, hhne]
    have hqa_K : Tendsto (fun n => (1 - (k₁ n : ℝ) / (N n : ℝ)) ^ (K₂ n)) atTop
        (nhds (Real.exp (-((β - 1) * a / c₁ ^ 2)))) := by
      refine tendsto_one_sub_pow_exp (Eventually.of_forall fun _ => by positivity) hk1N_zero ?_
      have hmul := hK2_lim.mul hkh1_lim
      rw [show (β - 1) / c₁ ^ 2 * a = (β - 1) * a / c₁ ^ 2 by ring] at hmul
      refine hmul.congr' ?_
      filter_upwards [hregime] with n ⟨_, _, _, hN8, hhpos⟩
      have hNne : (N n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hhne : ((d n : ℝ) / (N n : ℝ)) ^ 2 ≠ 0 := hhpos.ne'
      dsimp only [h]; field_simp [hNne, hhne]
    have hqb_K : Tendsto (fun n => (1 - (k₂ n : ℝ) / (N n : ℝ)) ^ (K₂ n)) atTop
        (nhds (Real.exp (-((β - 1) * b / c₁ ^ 2)))) := by
      refine tendsto_one_sub_pow_exp (Eventually.of_forall fun _ => by positivity) hk2N_zero ?_
      have hmul := hK2_lim.mul hkh2_lim
      rw [show (β - 1) / c₁ ^ 2 * b = (β - 1) * b / c₁ ^ 2 by ring] at hmul
      refine hmul.congr' ?_
      filter_upwards [hregime] with n ⟨_, _, _, hN8, hhpos⟩
      have hNne : (N n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hhne : ((d n : ℝ) / (N n : ℝ)) ^ 2 ≠ 0 := hhpos.ne'
      dsimp only [h]; field_simp [hNne, hhne]
    have hcomb := ((((tendsto_const_nhds (x := (1 : ℝ))).sub hqa_wK).sub hqb_wK).add
      (hqab_w.mul ((hqa_K.add hqb_K).sub (tendsto_const_nhds (x := (1 : ℝ))))))
    have halg : 1 - Real.exp (-(β * a / c₁ ^ 2)) - Real.exp (-(β * b / c₁ ^ 2)) +
        Real.exp (-((a + b) / c₁ ^ 2)) *
          (Real.exp (-((β - 1) * a / c₁ ^ 2)) + Real.exp (-((β - 1) * b / c₁ ^ 2)) - 1) =
        (1 - Real.exp (-a / c₁ ^ 2)) * (1 - Real.exp (-β * b / c₁ ^ 2)) +
        (1 - Real.exp (-β * a / c₁ ^ 2)) * (1 - Real.exp (-b / c₁ ^ 2)) -
        (1 - Real.exp (-a / c₁ ^ 2)) * (1 - Real.exp (-b / c₁ ^ 2)) := by
      have h1 : Real.exp (-(β * a / c₁ ^ 2)) = Real.exp (-β * a / c₁ ^ 2) := by congr 1; ring
      have h2 : Real.exp (-(β * b / c₁ ^ 2)) = Real.exp (-β * b / c₁ ^ 2) := by congr 1; ring
      have h3 : Real.exp (-((a + b) / c₁ ^ 2)) = Real.exp (-a / c₁ ^ 2) * Real.exp (-b / c₁ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have h4 : Real.exp (-a / c₁ ^ 2) * Real.exp (-((β - 1) * a / c₁ ^ 2)) =
          Real.exp (-β * a / c₁ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have h5 : Real.exp (-b / c₁ ^ 2) * Real.exp (-((β - 1) * b / c₁ ^ 2)) =
          Real.exp (-β * b / c₁ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1, h2, h3]
      linear_combination
        Real.exp (-b / c₁ ^ 2) * h4 + Real.exp (-a / c₁ ^ 2) * h5
    rw [halg] at hcomb
    exact hcomb.congr fun n => (sfpTreeHitProb_eq_alt (N n) (w n) (K₂ n) (k₁ n) (k₂ n)).symm
  exact (hP_lim.mul hjtp_lim).mul hhit_lim

/-- **Theorem 6 (conjunct 2).** Exact continuum closed form of `sfpFiniteYield`:
as `w n → ∞`, `d n / N n → 0`, `d n / √(w n * N n) → c₁ > 0`, `(w n + K₂ n) / w n → β ≥ 1`,
`sfpFiniteYield (N n) (d n) (w n) (K₂ n) → sfpDistYield c₁ β`. -/
theorem sfpFiniteYield_tendsto_sfpDistYield (c₁ β : ℝ) (N d w K₂ : ℕ → ℕ)
    (hc₁_pos : 0 < c₁) (hβ_ge1 : 1 ≤ β)
    (hvalid : ∀ᶠ n in atTop, 1 ≤ w n ∧ 1 ≤ d n ∧ d n + 2 ≤ N n)
    (hw_top : Tendsto (fun n => (w n : ℝ)) atTop atTop)
    (hθ_zero : Tendsto (fun n => (d n : ℝ) / (N n : ℝ)) atTop (nhds 0))
    (hc₁ : Tendsto (fun n => (d n : ℝ) / Real.sqrt ((w n : ℝ) * (N n : ℝ))) atTop (nhds c₁))
    (hβ : Tendsto (fun n => ((w n + K₂ n : ℕ) : ℝ) / (w n : ℝ)) atTop (nhds β)) :
    Tendsto (fun n => sfpFiniteYield (N n) (d n) (w n) (K₂ n)) atTop (nhds (sfpDistYield c₁ β)) := by
  -- Scaling parameters.
  let θ : ℕ → ℝ := fun n => (d n : ℝ) / (N n : ℝ)
  let h : ℕ → ℝ := fun n => (θ n) ^ 2
  have hh_zero : Tendsto h atTop (nhds 0) := by
    simpa [h] using hθ_zero.pow 2
  have hθ_lt_18 : ∀ᶠ n in atTop, θ n < 1 / 8 :=
    hθ_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  have hregime : ∀ᶠ n in atTop,
      1 ≤ w n ∧ 1 ≤ d n ∧ 4 * d n ≤ N n ∧ 8 ≤ N n ∧ 0 < h n := by
    filter_upwards [hvalid, hθ_lt_18] with n ⟨hw1, hd1, hdN2⟩ hlt
    have hNpos : (0 : ℝ) < (N n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd_lt : 8 * (d n : ℝ) < (N n : ℝ) := by
      have := (div_lt_iff₀ hNpos).mp hlt; linarith
    have h8d : 8 * d n ≤ N n := by
      have : ((8 * d n : ℕ) : ℝ) ≤ (N n : ℝ) := by push_cast; linarith
      exact_mod_cast this
    refine ⟨hw1, hd1, by omega, by omega, ?_⟩
    dsimp only [h, θ]; positivity
  -- Asymptotics of `P_n = (N / (2 w)) * h`, `A_n = w / (N * h)`, `B_n = (w + K₂) / (N * h)`,
  -- and `N * h = d^2 / N → +∞`.
  have hP_lim : Tendsto (fun n => ((N n : ℝ) / (2 * (w n : ℝ))) * h n) atTop (nhds (c₁ ^ 2 / 2)) := by
    have hsq : Tendsto (fun n => ((d n : ℝ) / Real.sqrt ((w n : ℝ) * (N n : ℝ))) ^ 2 / 2)
        atTop (nhds (c₁ ^ 2 / 2)) := (hc₁.pow 2).div_const 2
    refine hsq.congr' ?_
    filter_upwards [hvalid] with n ⟨hw1, _, hdN2⟩
    have hNpos : (0 : ℝ) < (N n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hwpos : (0 : ℝ) < (w n : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [h, θ]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hNpos.ne', hwpos.ne']
  have hA_lim : Tendsto (fun n => (w n : ℝ) / ((N n : ℝ) * h n)) atTop (nhds (1 / c₁ ^ 2)) := by
    have hinv : Tendsto (fun n => 1 / ((d n : ℝ) / Real.sqrt ((w n : ℝ) * (N n : ℝ))) ^ 2)
        atTop (nhds (1 / c₁ ^ 2)) := tendsto_const_nhds.div (hc₁.pow 2) (by positivity)
    refine hinv.congr' ?_
    filter_upwards [hvalid] with n ⟨hw1, hd1, hdN2⟩
    have hNpos : (0 : ℝ) < (N n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hwpos : (0 : ℝ) < (w n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdpos : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [h, θ]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hNpos.ne', hwpos.ne', hdpos.ne']
  have hB_lim : Tendsto (fun n => ((w n + K₂ n : ℕ) : ℝ) / ((N n : ℝ) * h n))
      atTop (nhds (β / c₁ ^ 2)) := by
    have hmul : Tendsto (fun n => (((w n + K₂ n : ℕ) : ℝ) / (w n : ℝ)) *
        ((w n : ℝ) / ((N n : ℝ) * h n))) atTop (nhds (β * (1 / c₁ ^ 2))) := hβ.mul hA_lim
    rw [show β * (1 / c₁ ^ 2) = β / c₁ ^ 2 by ring] at hmul
    refine hmul.congr' ?_
    filter_upwards [hvalid] with n ⟨hw1, _, _⟩
    have hwpos : (0 : ℝ) < (w n : ℝ) := Nat.cast_pos.mpr (by omega)
    field_simp [hwpos.ne']
  have hK2_lim : Tendsto (fun n => (K₂ n : ℝ) / ((N n : ℝ) * h n))
      atTop (nhds ((β - 1) / c₁ ^ 2)) := by
    have hsub := hB_lim.sub hA_lim
    rw [show β / c₁ ^ 2 - 1 / c₁ ^ 2 = (β - 1) / c₁ ^ 2 by ring] at hsub
    refine hsub.congr' ?_
    filter_upwards [hvalid] with n _
    push_cast; ring
  have hd2N_top : Tendsto (fun n => (d n : ℝ) ^ 2 / (N n : ℝ)) atTop atTop := by
    have hmul : Tendsto (fun n => (w n : ℝ) *
        ((d n : ℝ) / Real.sqrt ((w n : ℝ) * (N n : ℝ))) ^ 2) atTop atTop :=
      tendsto_atTop_mul_pos (by positivity : 0 < c₁ ^ 2) hw_top (hc₁.pow 2)
    refine hmul.congr' ?_
    filter_upwards [hvalid] with n ⟨hw1, _, hdN2⟩
    have hNpos : (0 : ℝ) < (N n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hwpos : (0 : ℝ) < (w n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hNpos.ne', hwpos.ne']
  have hNh_top : Tendsto (fun n => (N n : ℝ) * h n) atTop atTop := by
    refine hd2N_top.congr' ?_
    filter_upwards [hvalid] with n ⟨_, _, hdN2⟩
    have hNpos : (0 : ℝ) < (N n : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [h, θ]; field_simp [hNpos.ne']
  -- Split `sfpFiniteYield` into Main (`k₁ + k₂ ≤ (N - d) / 2`) + Tail (`(N - d) / 2 < k₁ + k₂`).
  let MainSum (n : ℕ) : ℝ :=
    ((N n : ℝ) / (2 * (w n : ℝ))) *
      ∑ k₁ ∈ Finset.Icc 1 (N n - d n - 1),
        ∑ k₂ ∈ (Finset.Icc 1 (N n - d n - k₁)).filter (fun k₂ => k₁ + k₂ ≤ (N n - d n) / 2),
          jointTreeProb (N n) (d n) k₁ k₂ * sfpTreeHitProb (N n) (w n) (K₂ n) k₁ k₂
  let TailSum (n : ℕ) : ℝ :=
    ((N n : ℝ) / (2 * (w n : ℝ))) *
      ∑ k₁ ∈ Finset.Icc 1 (N n - d n - 1),
        ∑ k₂ ∈ (Finset.Icc 1 (N n - d n - k₁)).filter (fun k₂ => (N n - d n) / 2 < k₁ + k₂),
          jointTreeProb (N n) (d n) k₁ k₂ * sfpTreeHitProb (N n) (w n) (K₂ n) k₁ k₂
  have hsplit : ∀ n, sfpFiniteYield (N n) (d n) (w n) (K₂ n) = MainSum n + TailSum n := by
    intro n
    unfold sfpFiniteYield
    dsimp only [MainSum, TailSum]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    have h := Finset.sum_filter_add_sum_filter_not
      (s := Finset.Icc 1 (N n - d n - k₁))
      (p := fun k₂ => k₁ + k₂ ≤ (N n - d n) / 2)
      (f := fun k₂ => jointTreeProb (N n) (d n) k₁ k₂ * sfpTreeHitProb (N n) (w n) (K₂ n) k₁ k₂)
    rw [← h]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k₂; simp only [Finset.mem_filter, not_le]
  -- Step 1: `TailSum → 0`.
  have hTail_zero : Tendsto TailSum atTop (nhds 0) := by
    have hexp_zero : Tendsto (fun n => Real.exp (-((d n : ℝ) ^ 2 / (N n : ℝ)) / 8)) atTop (nhds 0) := by
      have hneg : Tendsto (fun n => -((d n : ℝ) ^ 2 / (N n : ℝ)) / 8) atTop atBot := by
        have h1 : Tendsto (fun n => ((d n : ℝ) ^ 2 / (N n : ℝ)) * (1 / 8 : ℝ)) atTop atTop :=
          hd2N_top.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 8)
        have h2 := tendsto_neg_atTop_atBot.comp h1
        refine h2.congr fun n => ?_; dsimp only [Function.comp_apply]; ring
      exact Real.tendsto_exp_atBot.comp hneg
    have hub_zero : Tendsto (fun n =>
        200 * Real.exp 1 * (((w n + K₂ n : ℕ) : ℝ) / (w n : ℝ)) *
          Real.exp (-((d n : ℝ) ^ 2 / (N n : ℝ)) / 8)) atTop (nhds 0) := by
      have h1 := ((tendsto_const_nhds (x := 200 * Real.exp 1)).mul hβ).mul hexp_zero
      simpa using h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_zero ?_ ?_
    · filter_upwards [hregime] with n ⟨hw1, hd1, hd4, hN8, _⟩
      dsimp only [TailSum]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k₁ hk₁ => Finset.sum_nonneg fun k₂ hk₂ => ?_)
      have hk1' := Finset.mem_Icc.mp hk₁
      have hk2' := Finset.mem_Icc.mp (Finset.mem_filter.mp hk₂).1
      refine mul_nonneg ?_ (sfpTreeHitProb_nonneg (by omega) (by omega))
      unfold jointTreeProb; positivity
    · filter_upwards [hregime] with n ⟨hw1, hd1, hd4, hN8, _⟩
      exact sfpFiniteYield_tail_le hw1 hd1 hd4 hN8
  -- Step 2: Represent `MainSum n` as a 2D integral over `Ioi 0 ×ˢ Ioi 0` and apply DCT.
  let S_main (n : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 (N n - d n - 1)) ×ˢ (Finset.Icc 1 (N n - d n - 1))).filter
      (fun q => q.1 + q.2 ≤ (N n - d n) / 2)
  let box (n : ℕ) (k₁ k₂ : ℕ) : Set (ℝ × ℝ) :=
    Set.Ioc (((k₁ - 1 : ℕ) : ℝ) * h n) ((k₁ : ℝ) * h n) ×ˢ
    Set.Ioc (((k₂ - 1 : ℕ) : ℝ) * h n) ((k₂ : ℝ) * h n)
  let val (n : ℕ) (k₁ k₂ : ℕ) : ℝ :=
    ((N n : ℝ) / (2 * (w n : ℝ))) * h n *
      (jointTreeProb (N n) (d n) k₁ k₂ / (h n) ^ 3) *
      sfpTreeHitProb (N n) (w n) (K₂ n) k₁ k₂
  let stepMain (n : ℕ) (p : ℝ × ℝ) : ℝ :=
    ∑ q ∈ S_main n, (box n q.1 q.2).indicator (fun _ => val n q.1 q.2) p
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let μ_pos : Measure (ℝ × ℝ) := μ.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
  -- Exact integral identity: `∫ p, stepMain n p ∂μ_pos = MainSum n`.
  have hMain_int_eq : ∀ᶠ n in atTop, ∫ p, stepMain n p ∂μ_pos = MainSum n := by
    filter_upwards [hregime] with n ⟨hw1, hd1, hd4, hN8, hhpos⟩
    have hbox_int : ∀ q ∈ S_main n,
        Integrable ((box n q.1 q.2).indicator (fun _ => val n q.1 q.2)) μ_pos ∧
        ∫ p, (box n q.1 q.2).indicator (fun _ => val n q.1 q.2) p ∂μ_pos =
          (h n) ^ 2 * val n q.1 q.2 := by
      intro q hq
      have hq1 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
      have hq2 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2
      have hmeas : MeasurableSet (box n q.1 q.2) := measurableSet_Ioc.prod measurableSet_Ioc
      have hsub : box n q.1 q.2 ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
        intro ⟨a, b⟩ ⟨ha, hb⟩
        exact ⟨lt_of_le_of_lt (by positivity) ha.1, lt_of_le_of_lt (by positivity) hb.1⟩
      have hvol : μ_pos (box n q.1 q.2) = ENNReal.ofReal ((h n) ^ 2) := by
        dsimp only [μ_pos, μ, box]
        rw [Measure.restrict_apply hmeas, Set.inter_eq_left.mpr hsub, Measure.prod_prod,
          Real.volume_Ioc, Real.volume_Ioc]
        have hd1' : (q.1 : ℝ) * h n - ((q.1 - 1 : ℕ) : ℝ) * h n = h n := by
          rw [Nat.cast_sub hq1.1]; push_cast; ring
        have hd2' : (q.2 : ℝ) * h n - ((q.2 - 1 : ℕ) : ℝ) * h n = h n := by
          rw [Nat.cast_sub hq2.1]; push_cast; ring
        rw [hd1', hd2', ← ENNReal.ofReal_mul hhpos.le, sq]
      have hfin : μ_pos (box n q.1 q.2) < ⊤ := by rw [hvol]; exact ENNReal.ofReal_lt_top
      refine ⟨?_, ?_⟩
      · exact (integrableOn_const hfin.ne).integrable_indicator hmeas
      · rw [integral_indicator_const _ hmeas, smul_eq_mul, Measure.real_def, hvol,
          ENNReal.toReal_ofReal (sq_nonneg _)]
    have hsum_int : ∫ p, stepMain n p ∂μ_pos = ∑ q ∈ S_main n, (h n) ^ 2 * val n q.1 q.2 := by
      dsimp only [stepMain]
      rw [integral_finsetSum _ fun q hq => (hbox_int q hq).1]
      exact Finset.sum_congr rfl fun q hq => (hbox_int q hq).2
    rw [hsum_int]
    have hterm_eq : ∀ q : ℕ × ℕ, (h n) ^ 2 * val n q.1 q.2 =
        ((N n : ℝ) / (2 * (w n : ℝ))) *
          (jointTreeProb (N n) (d n) q.1 q.2 * sfpTreeHitProb (N n) (w n) (K₂ n) q.1 q.2) := by
      intro q; dsimp only [val]; field_simp [hhpos.ne']
    simp_rw [hterm_eq, ← Finset.mul_sum]
    dsimp only [MainSum]
    congr 1
    -- Match `∑ q ∈ S_main n` with the nested sum over `k₁, k₂`.
    have hS_eq : S_main n = ((Finset.Icc 1 (N n - d n - 1)).biUnion fun k₁ =>
        ((Finset.Icc 1 (N n - d n - k₁)).filter (fun k₂ => k₁ + k₂ ≤ (N n - d n) / 2)).map
          ⟨fun k₂ => (k₁, k₂), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨k₁, k₂⟩
      simp only [S_main, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_biUnion,
        Finset.mem_map]
      constructor
      · rintro ⟨⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, hle⟩
        exact ⟨k₁, ⟨h1a, h1b⟩, k₂, ⟨⟨h2a, by omega⟩, hle⟩, rfl⟩
      · rintro ⟨k₁', ⟨h1a, h1b⟩, k₂', ⟨⟨h2a, h2b⟩, hle⟩, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨⟨⟨h1a, h1b⟩, ⟨h2a, by omega⟩⟩, hle⟩
    rw [hS_eq, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k₁ _ => by rw [Finset.sum_map]; rfl
    · intro k₁ _ k₁' _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hq1
      obtain ⟨_, _, heq⟩ := Finset.mem_map.mp hq2
      exact hne (Prod.mk.inj heq).1.symm
  -- Evaluation of `stepMain n (a, b)` at any `(a, b) ∈ Ioi 0 ×ˢ Ioi 0`.
  have hstep_eval : ∀ n, 0 < h n → ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
      stepMain n p =
        if (Nat.ceil (p.1 / h n), Nat.ceil (p.2 / h n)) ∈ S_main n then
          val n (Nat.ceil (p.1 / h n)) (Nat.ceil (p.2 / h n))
        else 0 := by
    intro n hhpos ⟨a, b⟩ ⟨ha, hb⟩
    have ha0 : 0 < a := mem_Ioi.mp ha
    have hb0 : 0 < b := mem_Ioi.mp hb
    let k₁ := Nat.ceil (a / h n)
    let k₂ := Nat.ceil (b / h n)
    have hk1_pos : 1 ≤ k₁ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos ha0 hhpos)).ne'
    have hk2_pos : 1 ≤ k₂ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hb0 hhpos)).ne'
    have hmem_box : ∀ q ∈ S_main n, (a, b) ∈ box n q.1 q.2 ↔ q = (k₁, k₂) := by
      intro ⟨q₁, q₂⟩ hq
      have hq1 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
      have hq2 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2
      dsimp only [box]
      rw [Set.mem_prod, nat_ceil_div_eq_iff hhpos hq1.1, nat_ceil_div_eq_iff hhpos hq2.1,
        Prod.mk.injEq, eq_comm (a := q₁), eq_comm (a := q₂)]
    dsimp only [stepMain]
    change ∑ q ∈ S_main n, (box n q.1 q.2).indicator (fun _ => val n q.1 q.2) (a, b) =
      if (k₁, k₂) ∈ S_main n then val n k₁ k₂ else 0
    by_cases hmem : (k₁, k₂) ∈ S_main n
    · simp only [hmem, ↓reduceIte]
      rw [Finset.sum_eq_single (k₁, k₂)]
      · rw [Set.indicator_of_mem ((hmem_box (k₁, k₂) hmem).mpr rfl)]
      · intro q hq hne
        rw [Set.indicator_of_notMem (fun h => hne ((hmem_box q hq).mp h))]
      · intro hnot; exact absurd hmem hnot
    · simp only [hmem, ↓reduceIte]
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [Set.indicator_of_notMem fun h => hmem ((hmem_box q hq).mp h ▸ hq)]
  -- Measurability of `stepMain n`.
  have hF_meas : ∀ᶠ n in atTop, AEStronglyMeasurable (stepMain n) μ_pos := by
    refine Eventually.of_forall fun n => ?_
    have hm : Measurable (stepMain n) :=
      Finset.measurable_sum _ fun q _ =>
        measurable_const.indicator (measurableSet_Ioc.prod measurableSet_Ioc)
    exact hm.aestronglyMeasurable
  -- Integrable dominating function on `μ_pos`.
  let C_dom : ℝ := c₁ ^ 2 * (2 * β / c₁ ^ 2) ^ 2 * (4 * Real.exp 1)
  let bound : ℝ × ℝ → ℝ := fun p =>
    C_dom * ((1 / Real.sqrt p.1) * Real.exp (-(1 / 2 : ℝ) * p.1)) *
      ((1 / Real.sqrt p.2) * Real.exp (-(1 / 2 : ℝ) * p.2))
  have hbound_int : Integrable bound μ_pos := by
    have h1 := integrableOn_inv_sqrt_mul_exp (by norm_num : (0 : ℝ) < 1 / 2)
    have hprod : Integrable (fun p : ℝ × ℝ =>
        ((1 / Real.sqrt p.1) * Real.exp (-(1 / 2 : ℝ) * p.1)) *
        ((1 / Real.sqrt p.2) * Real.exp (-(1 / 2 : ℝ) * p.2))) μ_pos := by
      dsimp only [μ_pos, μ]; rw [← Measure.prod_restrict]; exact h1.mul_prod h1
    have hcm := hprod.const_mul C_dom
    refine hcm.congr (Eventually.of_forall fun p => ?_)
    dsimp only [bound]; ring
  -- Uniform domination `‖stepMain n p‖ ≤ bound p` for eventually all `n`.
  have hP_le : ∀ᶠ n in atTop, ((N n : ℝ) / (2 * (w n : ℝ))) * h n ≤ c₁ ^ 2 :=
    hP_lim.eventually (Iic_mem_nhds (by nlinarith : c₁ ^ 2 / 2 < c₁ ^ 2))
  have hB_le : ∀ᶠ n in atTop, ((w n + K₂ n : ℕ) : ℝ) / ((N n : ℝ) * h n) ≤ 2 * β / c₁ ^ 2 :=
    hB_lim.eventually (Iic_mem_nhds (by
      have hpos : 0 < β / c₁ ^ 2 := by positivity
      linarith [show 2 * β / c₁ ^ 2 = 2 * (β / c₁ ^ 2) by ring]))
  have hF_bound : ∀ᶠ n in atTop, ∀ᵐ p ∂μ_pos, ‖stepMain n p‖ ≤ bound p := by
    filter_upwards [hregime, hP_le, hB_le] with n ⟨hw1, hd1, hd4, hN8, hhpos⟩ hPn hBn
    refine ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi) fun ⟨a, b⟩ hp => ?_
    have ha0 : 0 < a := mem_Ioi.mp hp.1
    have hb0 : 0 < b := mem_Ioi.mp hp.2
    rw [hstep_eval n hhpos (a, b) hp]
    set k₁ := Nat.ceil (a / h n)
    set k₂ := Nat.ceil (b / h n)
    by_cases hmem : (k₁, k₂) ∈ S_main n
    · simp only [hmem, ↓reduceIte]
      have hq1 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hmem).1).1
      have hq2 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hmem).1).2
      have hmain : k₁ + k₂ ≤ (N n - d n) / 2 := (Finset.mem_filter.mp hmem).2
      have hk12_le : k₁ + k₂ ≤ N n := by omega
      have hval_nn : 0 ≤ val n k₁ k₂ := by
        dsimp only [val]
        refine mul_nonneg (mul_nonneg (by positivity) ?_) (sfpTreeHitProb_nonneg (by omega) hk12_le)
        refine div_nonneg ?_ (by positivity)
        unfold jointTreeProb; positivity
      rw [Real.norm_of_nonneg hval_nn]
      -- Upper bound `jointTreeProb / h^3` via `jointTreeProb_main_upper_bound`.
      have hjtp := jointTreeProb_main_upper_bound hd1 hd4 hN8 hq1.1 hq2.1 hmain
      have hkh1 : a ≤ (k₁ : ℝ) * h n := (div_le_iff₀ hhpos).mp (Nat.le_ceil (a / h n))
      have hkh2 : b ≤ (k₂ : ℝ) * h n := (div_le_iff₀ hhpos).mp (Nat.le_ceil (b / h n))
      have hkh1_pos : 0 < (k₁ : ℝ) * h n := lt_of_lt_of_le ha0 hkh1
      have hkh2_pos : 0 < (k₂ : ℝ) * h n := lt_of_lt_of_le hb0 hkh2
      have hjtp_h : jointTreeProb (N n) (d n) k₁ k₂ / (h n) ^ 3 ≤
          (4 * Real.exp 1) * (1 / ((k₁ : ℝ) * h n * Real.sqrt ((k₁ : ℝ) * h n))) *
            (1 / ((k₂ : ℝ) * h n * Real.sqrt ((k₂ : ℝ) * h n))) *
            Real.exp (-((k₁ : ℝ) * h n + (k₂ : ℝ) * h n) / 2) := by
        have hdiv := div_le_div_of_nonneg_right hjtp (pow_nonneg hhpos.le 3)
        refine le_trans hdiv (le_of_eq ?_)
        have hsq1 : Real.sqrt ((k₁ : ℝ) * h n) = Real.sqrt (k₁ : ℝ) * Real.sqrt (h n) :=
          Real.sqrt_mul (Nat.cast_nonneg k₁) _
        have hsq2 : Real.sqrt ((k₂ : ℝ) * h n) = Real.sqrt (k₂ : ℝ) * Real.sqrt (h n) :=
          Real.sqrt_mul (Nat.cast_nonneg k₂) _
        have hrexp : -((d n : ℝ) / (N n : ℝ)) ^ 2 * ((k₁ + k₂ : ℕ) : ℝ) / 2 =
            -((k₁ : ℝ) * h n + (k₂ : ℝ) * h n) / 2 := by
          dsimp only [h, θ]; push_cast; ring
        rw [hrexp, hsq1, hsq2]
        have hhne : h n ≠ 0 := hhpos.ne'
        have hsqhne : Real.sqrt (h n) ≠ 0 := by positivity
        have hk1ne : (k₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hk2ne : (k₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsqk1ne : Real.sqrt (k₁ : ℝ) ≠ 0 := by
          have : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr (by omega); positivity
        have hsqk2ne : Real.sqrt (k₂ : ℝ) ≠ 0 := by
          have : (0 : ℝ) < (k₂ : ℝ) := Nat.cast_pos.mpr (by omega); positivity
        field_simp [hhne, hsqhne, hk1ne, hk2ne, hsqk1ne, hsqk2ne]
        exact Real.sq_sqrt hhpos.le
      -- Upper bound `sfpTreeHitProb` via `sfpTreeHitProb_le_prod` + Bernoulli.
      have hhit_le : sfpTreeHitProb (N n) (w n) (K₂ n) k₁ k₂ ≤
          (2 * β / c₁ ^ 2) ^ 2 * (((k₁ : ℝ) * h n) * ((k₂ : ℝ) * h n)) := by
        have hprod := sfpTreeHitProb_le_prod (N := N n) (w := w n) (K₂ := K₂ n)
          (k₁ := k₁) (k₂ := k₂) (by omega) hk12_le
        have hk1N_nn : 0 ≤ (k₁ : ℝ) / (N n : ℝ) := by positivity
        have hk2N_nn : 0 ≤ (k₂ : ℝ) / (N n : ℝ) := by positivity
        have hk1N : (k₁ : ℝ) / (N n : ℝ) ≤ 1 := by
          rw [div_le_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast (show k₁ ≤ N n by omega)
        have hk2N : (k₂ : ℝ) / (N n : ℝ) ≤ 1 := by
          rw [div_le_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast (show k₂ ≤ N n by omega)
        have hb1 := one_sub_pow_le_mul_of_unit hk1N_nn hk1N (w n + K₂ n)
        have hb2 := one_sub_pow_le_mul_of_unit hk2N_nn hk2N (w n + K₂ n)
        have h1nn : 0 ≤ 1 - (1 - (k₁ : ℝ) / (N n : ℝ)) ^ (w n + K₂ n) := by
          have : (1 - (k₁ : ℝ) / (N n : ℝ)) ^ (w n + K₂ n) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
          linarith
        have h2nn : 0 ≤ 1 - (1 - (k₂ : ℝ) / (N n : ℝ)) ^ (w n + K₂ n) := by
          have : (1 - (k₂ : ℝ) / (N n : ℝ)) ^ (w n + K₂ n) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
          linarith
        have hmul := mul_le_mul hb1 hb2 h2nn (by positivity)
        refine le_trans hprod (le_trans hmul ?_)
        set Bn : ℝ := ((w n + K₂ n : ℕ) : ℝ) / ((N n : ℝ) * h n)
        have hBn_nn : 0 ≤ Bn := by dsimp only [Bn]; positivity
        have hrew : ((w n + K₂ n : ℕ) : ℝ) * ((k₁ : ℝ) / (N n : ℝ)) *
            (((w n + K₂ n : ℕ) : ℝ) * ((k₂ : ℝ) / (N n : ℝ))) =
            Bn ^ 2 * (((k₁ : ℝ) * h n) * ((k₂ : ℝ) * h n)) := by
          dsimp only [Bn]
          have hNne : (N n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hNne, hhpos.ne']
        rw [hrew]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hBn_nn hBn 2) (by positivity)
      -- Combine and cancel `(k₁ * h n)` and `(k₂ * h n)`, then use `a ≤ k₁ * h n`, `b ≤ k₂ * h n`.
      have h1 : val n k₁ k₂ ≤
          C_dom * ((1 / Real.sqrt ((k₁ : ℝ) * h n)) * Real.exp (-(1 / 2 : ℝ) * ((k₁ : ℝ) * h n))) *
            ((1 / Real.sqrt ((k₂ : ℝ) * h n)) * Real.exp (-(1 / 2 : ℝ) * ((k₂ : ℝ) * h n))) := by
        dsimp only [val]
        have hm1 : ((N n : ℝ) / (2 * (w n : ℝ))) * h n * (jointTreeProb (N n) (d n) k₁ k₂ / (h n) ^ 3) ≤
            c₁ ^ 2 * ((4 * Real.exp 1) * (1 / ((k₁ : ℝ) * h n * Real.sqrt ((k₁ : ℝ) * h n))) *
              (1 / ((k₂ : ℝ) * h n * Real.sqrt ((k₂ : ℝ) * h n))) *
              Real.exp (-((k₁ : ℝ) * h n + (k₂ : ℝ) * h n) / 2)) :=
          mul_le_mul hPn hjtp_h (div_nonneg (by unfold jointTreeProb; positivity) (by positivity)) (by positivity)
        have hm2 := mul_le_mul hm1 hhit_le (sfpTreeHitProb_nonneg (by omega) hk12_le) (by positivity)
        refine le_trans hm2 (le_of_eq ?_)
        have hexp_sp : Real.exp (-((k₁ : ℝ) * h n + (k₂ : ℝ) * h n) / 2) =
            Real.exp (-(1 / 2 : ℝ) * ((k₁ : ℝ) * h n)) *
            Real.exp (-(1 / 2 : ℝ) * ((k₂ : ℝ) * h n)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp_sp]
        dsimp only [C_dom]
        have hsq1 : Real.sqrt ((k₁ : ℝ) * h n) ≠ 0 := by positivity
        have hsq2 : Real.sqrt ((k₂ : ℝ) * h n) ≠ 0 := by positivity
        have hk1ne : (k₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hk2ne : (k₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hkh1_pos.ne', hkh2_pos.ne', hsq1, hsq2, hk1ne, hk2ne]
      refine le_trans h1 ?_
      dsimp only [bound]
      have hfa : (1 / Real.sqrt ((k₁ : ℝ) * h n)) * Real.exp (-(1 / 2 : ℝ) * ((k₁ : ℝ) * h n)) ≤
          (1 / Real.sqrt a) * Real.exp (-(1 / 2 : ℝ) * a) :=
        mul_le_mul
          ((one_div_le_one_div (by positivity) (by positivity)).mpr (Real.sqrt_le_sqrt hkh1))
          (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)
      have hfb : (1 / Real.sqrt ((k₂ : ℝ) * h n)) * Real.exp (-(1 / 2 : ℝ) * ((k₂ : ℝ) * h n)) ≤
          (1 / Real.sqrt b) * Real.exp (-(1 / 2 : ℝ) * b) :=
        mul_le_mul
          ((one_div_le_one_div (by positivity) (by positivity)).mpr (Real.sqrt_le_sqrt hkh2))
          (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)
      rw [mul_assoc C_dom, mul_assoc C_dom]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hfa hfb (by positivity) (by positivity)) (by positivity)
    · simp only [hmem, ↓reduceIte, norm_zero]
      dsimp only [bound]; positivity
  -- Pointwise limit of `stepMain n (a, b)` for every `(a, b) ∈ Ioi 0 ×ˢ Ioi 0`.
  let limFn : ℝ × ℝ → ℝ := fun p =>
    (c₁ ^ 2 / 2) *
      ((1 / (2 * Real.pi)) * (1 / (p.1 * Real.sqrt p.1)) * (1 / (p.2 * Real.sqrt p.2)) *
        Real.exp (-(p.1 + p.2) / 2)) *
      ((1 - Real.exp (-p.1 / c₁ ^ 2)) * (1 - Real.exp (-β * p.2 / c₁ ^ 2)) +
       (1 - Real.exp (-β * p.1 / c₁ ^ 2)) * (1 - Real.exp (-p.2 / c₁ ^ 2)) -
       (1 - Real.exp (-p.1 / c₁ ^ 2)) * (1 - Real.exp (-p.2 / c₁ ^ 2)))
  have hF_lim : ∀ᵐ p ∂μ_pos, Tendsto (fun n => stepMain n p) atTop (nhds (limFn p)) := by
    refine ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi) fun ⟨a, b⟩ hp => ?_
    obtain ⟨hmem_ev, hval_lim⟩ := sfp_pointwise_limit c₁ β N d w K₂ hc₁_pos hθ_zero hregime
      hP_lim hA_lim hB_lim hK2_lim hNh_top (mem_Ioi.mp hp.1) (mem_Ioi.mp hp.2)
    refine hval_lim.congr' ?_
    filter_upwards [hregime, hmem_ev] with n ⟨_, _, _, _, hhpos⟩ ⟨hk1_1, hk2_1, hk1_hi, hk2_hi, hmain⟩
    have hS : (Nat.ceil (a / h n), Nat.ceil (b / h n)) ∈ S_main n :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk1_1, hk1_hi⟩,
        Finset.mem_Icc.mpr ⟨hk2_1, hk2_hi⟩⟩, hmain⟩
    rw [hstep_eval n hhpos (a, b) hp]
    simp only [hS, ↓reduceIte]
    rfl
  -- Apply DCT!
  have hDCT := tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound hbound_int hF_lim
  have hMain_lim : Tendsto MainSum atTop (nhds (sfpDistYield c₁ β)) := by
    rw [show ∫ p, limFn p ∂μ_pos = sfpDistYield c₁ β from integral_sfp_limit_kernel c₁ β hc₁_pos hβ_ge1] at hDCT
    exact hDCT.congr' hMain_int_eq
  -- Combine `MainSum → sfpDistYield c₁ β` and `TailSum → 0`.
  have htotal := hMain_lim.add hTail_zero
  rw [add_zero] at htotal
  exact htotal.congr fun n => (hsplit n).symm

end
end VowParallelCollision
