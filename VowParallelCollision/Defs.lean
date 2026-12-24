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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Definitions and Foundational Utilities

Exact definitional mirror of every definition in `Challenge.lean`, followed by lightweight
utility lemmas on `unifProb`, `unifExpect`, `trailLen`, `trailsCollideAt`, `sfpDetects`,
`owDetects`, and fiber cardinalities `card_Fcol_eq` / `card_Fyy_eq`.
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

/-! ### Basic probability and expectation utilities -/

lemma unifProb_nonneg {α : Type*} [Fintype α] (P : α → Prop) : 0 ≤ unifProb P := by
  unfold unifProb
  positivity

lemma unifProb_le_one {α : Type*} [Fintype α] (P : α → Prop) : unifProb P ≤ 1 := by
  unfold unifProb
  by_cases h : Fintype.card α = 0
  · simp [h]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))]
    exact_mod_cast (Finset.card_filter_le Finset.univ P)

lemma unifProb_mono {α : Type*} [Fintype α] {P Q : α → Prop} (hPQ : ∀ a, P a → Q a) :
    unifProb P ≤ unifProb Q := by
  unfold unifProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : Finset.univ.filter P ⊆ Finset.univ.filter Q := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact hPQ a ha
  exact_mod_cast Finset.card_le_card hsub

lemma unifProb_union_le {α : Type*} [Fintype α] (P Q : α → Prop) :
    unifProb (fun a => P a ∨ Q a) ≤ unifProb P + unifProb Q := by
  unfold unifProb
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at ha ⊢
  exact ha

lemma unifExpect_add {α : Type*} [Fintype α] (X Y : α → ℝ) :
    unifExpect (fun a => X a + Y a) = unifExpect X + unifExpect Y := by
  simp [unifExpect, Finset.sum_add_distrib, add_div]

lemma unifExpect_const_mul {α : Type*} [Fintype α] (c : ℝ) (X : α → ℝ) :
    unifExpect (fun a => c * X a) = c * unifExpect X := by
  simp [unifExpect, ← Finset.mul_sum, mul_div_assoc]

lemma unifExpect_sum {α ι : Type*} [Fintype α] (s : Finset ι) (X : ι → α → ℝ) :
    unifExpect (fun a => ∑ i ∈ s, X i a) = ∑ i ∈ s, unifExpect (X i) := by
  unfold unifExpect
  rw [Finset.sum_comm, Finset.sum_div]

lemma unifProb_eq_unifExpect_ite {α : Type*} [Fintype α] (P : α → Prop) :
    unifProb P = unifExpect (fun a => if P a then (1 : ℝ) else 0) := by
  simp [unifProb, unifExpect, Finset.sum_boole]

/-! ### Basic trail and detector symmetries -/

lemma trailLen_pos_of_pos {N d L : ℕ} (hL : 1 ≤ L) (f : Fin N → Fin N) (x : Fin N) :
    1 ≤ trailLen d f L x := by
  cases L with
  | zero => omega
  | succ L' =>
    simp only [trailLen]
    split_ifs <;> omega

lemma trailLen_le {N d L : ℕ} (f : Fin N → Fin N) (x : Fin N) :
    trailLen d f L x ≤ L := by
  induction L generalizing x with
  | zero => simp [trailLen]
  | succ L ih =>
    simp only [trailLen]
    split_ifs
    · omega
    · have := ih (f x); omega

lemma trailsCollideAt_symm {N d L : ℕ} {f : Fin N → Fin N} {x₁ x₂ u v : Fin N} :
    trailsCollideAt d L f x₁ x₂ v u ↔ trailsCollideAt d L f x₂ x₁ u v := by
  unfold trailsCollideAt
  constructor <;> rintro ⟨h1, h2, hdp, hne, hfeq, ht1, ht2⟩
  · exact ⟨h2, h1, hdp.symm, hne.symm, hfeq.symm, ht2, ht1⟩
  · exact ⟨h2, h1, hdp.symm, hne.symm, hfeq.symm, ht2, ht1⟩

lemma sfpDetects_symm {N d L w K₂ : ℕ} {f : Fin N → Fin N} {x₁ : Fin w → Fin N}
    {x₂ : Fin K₂ → Fin N} {u v : Fin N} :
    sfpDetects (d := d) (L := L) f x₁ x₂ v u ↔ sfpDetects (d := d) (L := L) f x₁ x₂ u v := by
  unfold sfpDetects
  constructor
  · rintro (⟨i, j, hij, h⟩ | ⟨i, j, h | h⟩)
    · exact Or.inl ⟨j, i, hij.symm, trailsCollideAt_symm.mp h⟩
    · exact Or.inr ⟨i, j, Or.inr (trailsCollideAt_symm.mp h)⟩
    · exact Or.inr ⟨i, j, Or.inl (trailsCollideAt_symm.mp h)⟩
  · rintro (⟨i, j, hij, h⟩ | ⟨i, j, h | h⟩)
    · exact Or.inl ⟨j, i, hij.symm, trailsCollideAt_symm.mpr h⟩
    · exact Or.inr ⟨i, j, Or.inr (trailsCollideAt_symm.mpr h)⟩
    · exact Or.inr ⟨i, j, Or.inl (trailsCollideAt_symm.mpr h)⟩

lemma owDetects_symm {N d L w K : ℕ} {f : Fin N → Fin N} {x₀ : Fin K → Fin N} {u v : Fin N} :
    owDetects (d := d) (L := L) (w := w) f x₀ v u ↔
      owDetects (d := d) (L := L) (w := w) f x₀ u v := by
  unfold owDetects
  constructor <;> rintro ⟨i, k, hik, h | h, hno⟩
  · exact ⟨i, k, hik, Or.inr h, hno⟩
  · exact ⟨i, k, hik, Or.inl h, hno⟩
  · exact ⟨i, k, hik, Or.inr h, hno⟩
  · exact ⟨i, k, hik, Or.inl h, hno⟩

/-! ### Exact fiber cardinalities for collision conditioning -/

lemma card_Fcol_eq {N : ℕ} {u v : Fin N} (huv : u ≠ v) :
    (Finset.univ.filter (fun f : Fin N → Fin N => f u = f v)).card = N ^ (N - 1) := by
  let S : Finset (Fin N) := Finset.univ.erase u
  have hvS : v ∈ S := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  let e : {f : Fin N → Fin N // f ∈ Finset.univ.filter (fun f : Fin N → Fin N => f u = f v)} ≃
      (↥S → Fin N) :=
    { toFun := fun f x => f.1 x.1
      invFun := fun g =>
        ⟨fun x => if hx : x = u then g ⟨v, hvS⟩ else g ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩,
          by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, dite_true, huv.symm, dite_false]⟩
      left_inv := fun f => by
        ext x
        have hfu : f.1 u = f.1 v := (Finset.mem_filter.mp f.2).2
        by_cases hx : x = u
        · subst hx; simp [hfu]
        · simp [hx]
      right_inv := fun g => by
        ext ⟨x, hx⟩
        have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
        simp [hxu] }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe] at hcard
  have hScard : S.card = N - 1 := by
    simp [S, Finset.card_erase_of_mem]
  rw [hcard, hScard, Fintype.card_fin]

lemma card_Fyy_eq {N : ℕ} {u v : Fin N} (huv : u ≠ v) (y : Fin N) :
    (Finset.univ.filter (fun f : Fin N → Fin N => f u = y ∧ f v = y)).card = N ^ (N - 2) := by
  let S : Finset (Fin N) := (Finset.univ.erase u).erase v
  let e : {f : Fin N → Fin N // f ∈ Finset.univ.filter (fun f : Fin N → Fin N => f u = y ∧ f v = y)} ≃
      (↥S → Fin N) :=
    { toFun := fun f x => f.1 x.1
      invFun := fun g =>
        ⟨fun x =>
          if hxu : x = u then y
          else if hxv : x = v then y
          else g ⟨x, Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ x⟩⟩⟩,
          by
            simp only [Finset.mem_filter, Finset.mem_univ, dite_true, huv.symm, dite_false,
              and_self]⟩
      left_inv := fun f => by
        ext x
        obtain ⟨hfu, hfv⟩ := (Finset.mem_filter.mp f.2).2
        by_cases hxu : x = u
        · subst hxu; simp [hfu]
        · by_cases hxv : x = v
          · subst hxv; simp [hxu, hfv]
          · simp [hxu, hxv]
      right_inv := fun g => by
        ext ⟨x, hx⟩
        have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
        have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [hxu, hxv] }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe] at hcard
  have hvmem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  have hScard : S.card = N - 2 := by
    rw [Finset.card_erase_of_mem hvmem, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, Fintype.card_fin]
    omega
  rw [hcard, hScard, Fintype.card_fin]

end
end VowParallelCollision
