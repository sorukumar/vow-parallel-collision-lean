/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import VowParallelCollision.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Map `q`-Trail Transfer Lemma (Theorem 9(ii))

Transposes the `q`-trail law equivalence of `quotient-rho-mixing-lean` to direct iteration
of a degree-`< t` polynomial self-map `polyMap c x = ∑ j : Fin t, c j * x ^ j.val` over any
finite field `F` whenever `q * L ≤ t`.
-/

@[expose] public section

namespace VowParallelCollision

open scoped BigOperators Classical
noncomputable section

private def funSplitEquiv {α : Type*} {m t : ℕ} (hm : m ≤ t) :
    (Fin t → α) ≃ (Fin m → α) × (Fin (t - m) → α) where
  toFun c :=
    (fun i => c ⟨i.val, lt_of_lt_of_le i.isLt hm⟩,
     fun j => c ⟨m + j.val, by omega⟩)
  invFun p k :=
    if h : k.val < m then p.1 ⟨k.val, h⟩
    else p.2 ⟨k.val - m, by omega⟩
  left_inv c := by
    funext k
    by_cases h : k.val < m
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp [i.isLt]
    · have hnot : ¬ (m + i.val < m) := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp; omega))

private lemma sum_fin_split {M : Type*} [AddCommMonoid M] {m t : ℕ} (hm : m ≤ t) (f : Fin t → M) :
    ∑ j : Fin t, f j =
      (∑ i : Fin m, f ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) +
      (∑ j : Fin (t - m), f ⟨m + j.val, by omega⟩) := by
  have h1 : ∑ j : Fin t, f j = ∑ j : Fin (m + (t - m)), f ⟨j.val, by omega⟩ := by
    refine Fintype.sum_equiv (finCongr (Nat.add_sub_of_le hm).symm) _ _ (fun j => ?_)
    rfl
  rw [h1, Fin.sum_univ_add]
  rfl

/-- Exact `m`-wise evaluation fiber cardinality for `polyMap` when `m ≤ t`:
for any `m` distinct field elements `u : Fin m → F` and targets `y : Fin m → F`,
there are exactly `|F| ^ (t - m)` coefficient vectors `c : Fin t → F` with `polyMap c (u i) = y i`. -/
lemma card_polyMap_eval_eq {F : Type*} [Field F] [Fintype F] {m t : ℕ} (hm : m ≤ t)
    (u : Fin m → F) (hu : Function.Injective u) (y : Fin m → F) :
    (Finset.univ.filter (fun c : Fin t → F => ∀ i : Fin m, polyMap c (u i) = y i)).card =
      (Fintype.card F) ^ (t - m) := by
  let V : Matrix (Fin m) (Fin m) F := Matrix.vandermonde u
  have hdet : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.2 hu
  have hunit : IsUnit V.det := isUnit_iff_ne_zero.2 hdet
  have hVinv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hunit
  have hVmul : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hunit
  let shift : (Fin (t - m) → F) → (Fin m → F) :=
    fun c₂ i => ∑ j : Fin (t - m), c₂ j * (u i) ^ (m + j.val)
  let evalEquiv : (Fin t → F) ≃ (Fin m → F) × (Fin (t - m) → F) :=
    { toFun := fun c =>
        let p := funSplitEquiv hm c
        (V.mulVec p.1 + shift p.2, p.2)
      invFun := fun q =>
        (funSplitEquiv hm).symm (V⁻¹.mulVec (q.1 - shift q.2), q.2)
      left_inv := fun c => by
        dsimp only
        have h1 : V⁻¹.mulVec (V.mulVec (funSplitEquiv hm c).1 + shift (funSplitEquiv hm c).2 -
            shift (funSplitEquiv hm c).2) = (funSplitEquiv hm c).1 := by
          rw [add_sub_cancel_right, Matrix.mulVec_mulVec, hVinv, Matrix.one_mulVec]
        rw [h1, Prod.mk.eta, (funSplitEquiv hm).symm_apply_apply]
      right_inv := fun q => by
        dsimp only
        rw [(funSplitEquiv hm).apply_symm_apply]
        ext i
        · simp only [Pi.add_apply, Matrix.mulVec_mulVec, hVmul, Matrix.one_mulVec, Pi.sub_apply,
            sub_add_cancel]
        · rfl }
  have heval_eq : ∀ (c : Fin t → F) (i : Fin m), polyMap c (u i) = (evalEquiv c).1 i := by
    intro c i
    unfold polyMap
    rw [sum_fin_split hm (fun j : Fin t => c j * (u i) ^ j.val)]
    simp only [evalEquiv, Equiv.coe_fn_mk, Pi.add_apply, Matrix.mulVec, dotProduct, V,
      Matrix.vandermonde_apply, shift, funSplitEquiv]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    exact mul_comm _ _
  let fiberEquiv :
      {c : Fin t → F // c ∈ Finset.univ.filter (fun c : Fin t → F => ∀ i : Fin m, polyMap c (u i) = y i)} ≃
        (Fin (t - m) → F) :=
    { toFun := fun c => (evalEquiv c.1).2
      invFun := fun c₂ =>
        ⟨evalEquiv.symm (y, c₂), by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
          rw [heval_eq, evalEquiv.apply_symm_apply]⟩
      left_inv := fun ⟨c, hc⟩ => by
        apply Subtype.ext
        dsimp only
        have hy : (evalEquiv c).1 = y := funext fun i => (heval_eq c i).symm.trans ((Finset.mem_filter.mp hc).2 i)
        have hpair : (y, (evalEquiv c).2) = evalEquiv c := by rw [← hy]
        rw [hpair, evalEquiv.symm_apply_apply]
      right_inv := fun c₂ => by
        dsimp only
        rw [evalEquiv.apply_symm_apply] }
  have hc := Fintype.card_congr fiberEquiv
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using hc

private lemma trailMatch_iff_step {F : Type*} {q L : ℕ} (g : F → F) (x₀ : Fin q → F)
    (τ : Fin q → Fin (L + 1) → F) :
    (∀ (i : Fin q) (s : Fin (L + 1)), g^[s.val] (x₀ i) = τ i s) ↔
      (x₀ = fun i => τ i ⟨0, Nat.zero_lt_succ L⟩) ∧
        (∀ (i : Fin q) (s : Fin L), g (τ i ⟨s.val, by omega⟩) = τ i ⟨s.val + 1, by omega⟩) := by
  constructor
  · intro h
    refine ⟨funext fun i => ?_, fun i s => ?_⟩
    · simpa using h i ⟨0, Nat.zero_lt_succ L⟩
    · have h1 := h i ⟨s.val, by omega⟩
      have h2 := h i ⟨s.val + 1, by omega⟩
      rw [Function.iterate_succ_apply', h1] at h2
      exact h2
  · rintro ⟨hx0, hstep⟩ i ⟨n, hn⟩
    induction n with
    | zero => simp [hx0]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      exact hstep i ⟨n, by omega⟩

/-- **Theorem 9(ii).** Exact `q`-trail law equivalence between a uniform degree-`< t` polynomial
self-map `polyMap` and a uniform random function `F → F` whenever `q * L ≤ t`. -/
theorem polyMap_qtrail_equiv {F : Type*} [Field F] [Fintype F] {q L t : ℕ} (hqt : q * L ≤ t)
    (τ : Fin q → Fin (L + 1) → F) :
    unifProb (fun p : (Fin t → F) × (Fin q → F) =>
      ∀ (i : Fin q) (s : Fin (L + 1)), (polyMap p.1)^[s.val] (p.2 i) = τ i s) =
    unifProb (fun p : (F → F) × (Fin q → F) =>
      ∀ (i : Fin q) (s : Fin (L + 1)), p.1^[s.val] (p.2 i) = τ i s) := by
  let x₀star : Fin q → F := fun i => τ i ⟨0, Nat.zero_lt_succ L⟩
  let stepProp (g : F → F) : Prop :=
    ∀ (i : Fin q) (s : Fin L), g (τ i ⟨s.val, by omega⟩) = τ i ⟨s.val + 1, by omega⟩
  have hcard_prod : ∀ {α : Type _} [Fintype α] (Q : α → Prop),
      (Finset.univ.filter (fun p : α × (Fin q → F) => p.2 = x₀star ∧ Q p.1)).card =
        (Finset.univ.filter Q).card := by
    intro α _ Q
    let e : {p : α × (Fin q → F) // p ∈ Finset.univ.filter (fun p : α × (Fin q → F) => p.2 = x₀star ∧ Q p.1)} ≃
        {a : α // a ∈ Finset.univ.filter Q} :=
      { toFun := fun ⟨p, hp⟩ => ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩⟩
        invFun := fun ⟨a, ha⟩ => ⟨(a, x₀star), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp ha).2⟩⟩
        left_inv := fun ⟨⟨a, x⟩, hp⟩ => by
          apply Subtype.ext
          exact Prod.ext rfl ((Finset.mem_filter.mp hp).2.1).symm
        right_inv := fun ⟨_, _⟩ => rfl }
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  have hL_eq :
      (Finset.univ.filter (fun p : (Fin t → F) × (Fin q → F) =>
        ∀ (i : Fin q) (s : Fin (L + 1)), (polyMap p.1)^[s.val] (p.2 i) = τ i s)).card =
      (Finset.univ.filter (fun c : Fin t → F => stepProp (polyMap c))).card := by
    have hfilt :
        Finset.univ.filter (fun p : (Fin t → F) × (Fin q → F) =>
          ∀ (i : Fin q) (s : Fin (L + 1)), (polyMap p.1)^[s.val] (p.2 i) = τ i s) =
        Finset.univ.filter (fun p : (Fin t → F) × (Fin q → F) =>
          p.2 = x₀star ∧ stepProp (polyMap p.1)) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact trailMatch_iff_step (polyMap p.1) p.2 τ
    rw [hfilt]
    convert hcard_prod (fun c => stepProp (polyMap c))
  have hR_eq :
      (Finset.univ.filter (fun p : (F → F) × (Fin q → F) =>
        ∀ (i : Fin q) (s : Fin (L + 1)), p.1^[s.val] (p.2 i) = τ i s)).card =
      (Finset.univ.filter stepProp).card := by
    have hfilt :
        Finset.univ.filter (fun p : (F → F) × (Fin q → F) =>
          ∀ (i : Fin q) (s : Fin (L + 1)), p.1^[s.val] (p.2 i) = τ i s) =
        Finset.univ.filter (fun p : (F → F) × (Fin q → F) =>
          p.2 = x₀star ∧ stepProp p.1) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact trailMatch_iff_step p.1 p.2 τ
    rw [hfilt]
    convert hcard_prod stepProp
  unfold unifProb
  have hL_eq' :
      (@Finset.filter ((Fin t → F) × (Fin q → F))
        (fun p => ∀ (i : Fin q) (s : Fin (L + 1)), (polyMap p.1)^[s.val] (p.2 i) = τ i s)
        (Classical.decPred _) Finset.univ).card =
      (Finset.univ.filter (fun c : Fin t → F => stepProp (polyMap c))).card := by
    convert hL_eq
  have hR_eq' :
      (@Finset.filter ((F → F) × (Fin q → F))
        (fun p => ∀ (i : Fin q) (s : Fin (L + 1)), p.1^[s.val] (p.2 i) = τ i s)
        (Classical.decPred _) Finset.univ).card =
      (Finset.univ.filter stepProp).card := by
    convert hR_eq
  rw [hL_eq', hR_eq', Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  by_cases hcons : ∃ g₀ : F → F, stepProp g₀
  · obtain ⟨g₀, hg₀⟩ := hcons
    let U : Finset F :=
      (Finset.univ : Finset (Fin q × Fin L)).image (fun p => τ p.1 ⟨p.2.val, by omega⟩)
    have hU_le : U.card ≤ t := by
      calc U.card ≤ (Finset.univ : Finset (Fin q × Fin L)).card := Finset.card_image_le
        _ = q * L := by simp
        _ ≤ t := hqt
    have hU_le_F : U.card ≤ Fintype.card F := Finset.card_le_univ U
    have hstep_iff : ∀ g : F → F, stepProp g ↔ ∀ u ∈ U, g u = g₀ u := by
      intro g
      constructor
      · intro hg u hu
        obtain ⟨⟨i, s⟩, _, rfl⟩ := Finset.mem_image.mp hu
        exact (hg i s).trans (hg₀ i s).symm
      · intro hagree i s
        have hmem : τ i ⟨s.val, by omega⟩ ∈ U :=
          Finset.mem_image.mpr ⟨(i, s), Finset.mem_univ _, rfl⟩
        exact (hagree _ hmem).trans (hg₀ i s)
    -- Left cardinality via Vandermonde bijection
    set m := U.card
    let eU : Fin m ≃ {u : F // u ∈ U} := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
    let uVec : Fin m → F := fun a => (eU a).1
    have hu_inj : Function.Injective uVec := fun a₁ a₂ h => eU.injective (Subtype.ext h)
    have hpoly_card :
        (Finset.univ.filter (fun c : Fin t → F => stepProp (polyMap c))).card =
          (Fintype.card F) ^ (t - m) := by
      have hfilt :
          Finset.univ.filter (fun c : Fin t → F => stepProp (polyMap c)) =
          Finset.univ.filter (fun c : Fin t → F => ∀ a : Fin m, polyMap c (uVec a) = g₀ (uVec a)) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hstep_iff]
        constructor
        · intro hc a; exact hc (uVec a) (eU a).2
        · intro hc w hw
          have := hc (eU.symm ⟨w, hw⟩)
          simpa [uVec] using this
      rw [hfilt]
      exact card_polyMap_eval_eq hU_le uVec hu_inj (fun a => g₀ (uVec a))
    -- Right cardinality via restriction to `univ \ U`
    have hfull_card :
        (Finset.univ.filter stepProp).card = (Fintype.card F) ^ (Fintype.card F - m) := by
      let eFull : {g : F → F // g ∈ Finset.univ.filter stepProp} ≃ (↥(Finset.univ \ U) → F) :=
        { toFun := fun g x => g.1 x.1
          invFun := fun h =>
            ⟨fun x => if hx : x ∈ U then g₀ x else h ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (hstep_iff (fun x => if hx : x ∈ U then g₀ x else h ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩)).mpr
                  (fun u hu => by simp [hu])⟩⟩
          left_inv := fun ⟨g, hg⟩ => by
            apply Subtype.ext; funext x; dsimp only
            by_cases hx : x ∈ U
            · simp only [hx, ↓reduceDIte]
              exact ((hstep_iff g).mp (Finset.mem_filter.mp hg).2 x hx).symm
            · simp [hx]
          right_inv := fun h => by
            funext ⟨x, hx⟩
            have hxn : x ∉ U := (Finset.mem_sdiff.mp hx).2
            simp [hxn] }
      have hc := Fintype.card_congr eFull
      rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe,
        Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ] at hc
      exact hc
    rw [hpoly_card, hfull_card]
    have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.2 Fintype.card_pos
    push_cast
    have hpow1 : (Fintype.card F : ℝ) ^ t = (Fintype.card F : ℝ) ^ m * (Fintype.card F : ℝ) ^ (t - m) := by
      rw [← pow_add, Nat.add_sub_of_le hU_le]
    have hpow2 : (Fintype.card F : ℝ) ^ Fintype.card F =
        (Fintype.card F : ℝ) ^ m * (Fintype.card F : ℝ) ^ (Fintype.card F - m) := by
      rw [← pow_add, Nat.add_sub_of_le hU_le_F]
    rw [hpow1, hpow2]
    field_simp [hFpos.ne']
  · -- Inconsistent `τ`: both filtered sets are empty
    have h1 : (Finset.univ.filter (fun c : Fin t → F => stepProp (polyMap c))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro c hc
      exact hcons ⟨polyMap c, (Finset.mem_filter.mp hc).2⟩
    have h2 : (Finset.univ.filter stepProp).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro g hg
      exact hcons ⟨g, (Finset.mem_filter.mp hg).2⟩
    rw [h1, h2]
    simp

end
end VowParallelCollision
