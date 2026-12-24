/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import VowParallelCollision.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rooted Cayley Forests and Finite Abel Sum Identities

Proves the exact rooted forest count `k (k + m)^{m - 1}` (`abelTerm m k`), Cayley's
`n^{n - 2}` specialization, Abel's binomial identity, Abel's Form II identity, and the
single-tree and joint-pair DP normalization identities required for Theorem 1 (`M1`).
-/

@[expose] public section

namespace VowParallelCollision

open scoped BigOperators Classical
noncomputable section

/-! ### Generalized rooted forests on sum types `V ⊕ R` -/

def sumStep {V R : Type*} (p : V → V ⊕ R) : V ⊕ R → V ⊕ R
  | Sum.inl v => p v
  | Sum.inr r => Sum.inr r

def isSumForest {V R : Type*} (p : V → V ⊕ R) : Prop :=
  ∀ v : V, ∃ t : ℕ, ((sumStep p)^[t] (Sum.inl v)).isRight

private def sumGetRight {α β : Type*} : (z : α ⊕ β) → z.isRight = true → β
  | Sum.inr b, _ => b

private def sumGetLeft {α β : Type*} : (z : α ⊕ β) → z.isRight = false → α
  | Sum.inl a, _ => a

private lemma sum_inr_getRight {α β : Type*} (z : α ⊕ β) (h : z.isRight = true) :
    Sum.inr (sumGetRight z h) = z := by
  cases z with
  | inl a => simp at h
  | inr b => rfl

private lemma sum_inl_getLeft {α β : Type*} (z : α ⊕ β) (h : z.isRight = false) :
    Sum.inl (sumGetLeft z h) = z := by
  cases z with
  | inl a => rfl
  | inr b => simp at h

private lemma sumGetLeft_eq_of_eq_inl {α β : Type*} {z : α ⊕ β} {a : α}
    (h : z.isRight = false) (hz : z = Sum.inl a) : sumGetLeft z h = a := by
  subst hz; rfl

private lemma sumGetRight_eq_of_eq_inr {α β : Type*} {z : α ⊕ β} {b : β}
    (h : z.isRight = true) (hz : z = Sum.inr b) : sumGetRight z h = b := by
  subst hz; rfl

lemma sumStep_iterate_inr {V R : Type*} (p : V → V ⊕ R) (r : R) (t : ℕ) :
    (sumStep p)^[t] (Sum.inr r) = Sum.inr r := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih]; rfl

lemma sumStep_iterate_eq_of_isRight {V R : Type*} (p : V → V ⊕ R) {z : V ⊕ R} {t₁ t₂ : ℕ}
    (h : ((sumStep p)^[t₁] z).isRight = true) (hle : t₁ ≤ t₂) :
    (sumStep p)^[t₂] z = (sumStep p)^[t₁] z := by
  have hsub : t₂ = (t₂ - t₁) + t₁ := by omega
  rw [hsub, Function.iterate_add_apply]
  cases hz : (sumStep p)^[t₁] z with
  | inl v => rw [hz] at h; simp at h
  | inr r => exact sumStep_iterate_inr p r (t₂ - t₁)

lemma sumStep_iterate_eq_of_both_isRight {V R : Type*} (p : V → V ⊕ R) {z : V ⊕ R} {t₁ t₂ : ℕ}
    (h₁ : ((sumStep p)^[t₁] z).isRight = true) (h₂ : ((sumStep p)^[t₂] z).isRight = true) :
    (sumStep p)^[t₁] z = (sumStep p)^[t₂] z := by
  rcases le_total t₁ t₂ with hle | hle
  · exact (sumStep_iterate_eq_of_isRight p h₁ hle).symm
  · exact sumStep_iterate_eq_of_isRight p h₂ hle

private lemma sumStep_iterate_map {V₁ R₁ V₂ R₂ : Type*} (eV : V₁ ≃ V₂) (eR : R₁ ≃ R₂)
    (p : V₁ → V₁ ⊕ R₁) (t : ℕ) (z : V₁ ⊕ R₁) :
    (sumStep (fun v => Sum.map eV eR (p (eV.symm v))))^[t] (Sum.map eV eR z) =
      Sum.map eV eR ((sumStep p)^[t] z) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    cases (sumStep p)^[t] z with
    | inl v => simp [sumStep]
    | inr r => simp [sumStep]

lemma card_isSumForest_congr {V₁ R₁ V₂ R₂ : Type*} [Fintype V₁] [Fintype R₁]
    [Fintype V₂] [Fintype R₂] [DecidableEq V₁] [DecidableEq V₂]
    (eV : V₁ ≃ V₂) (eR : R₁ ≃ R₂) :
    (Finset.univ.filter (isSumForest (V := V₁) (R := R₁))).card =
      (Finset.univ.filter (isSumForest (V := V₂) (R := R₂))).card := by
  let fwd : (V₁ → V₁ ⊕ R₁) → (V₂ → V₂ ⊕ R₂) := fun p v => Sum.map eV eR (p (eV.symm v))
  let bwd : (V₂ → V₂ ⊕ R₂) → (V₁ → V₁ ⊕ R₁) := fun q v => Sum.map eV.symm eR.symm (q (eV v))
  have hiff : ∀ p : V₁ → V₁ ⊕ R₁, isSumForest (fwd p) ↔ isSumForest p := by
    intro p
    constructor
    · intro hp v
      obtain ⟨t, ht⟩ := hp (eV v)
      refine ⟨t, ?_⟩
      have hmap := sumStep_iterate_map eV eR p t (Sum.inl v)
      simp only [Sum.map_inl] at hmap
      rw [hmap] at ht
      cases hz : (sumStep p)^[t] (Sum.inl v) <;> simp [hz] at ht ⊢
    · intro hp v
      obtain ⟨t, ht⟩ := hp (eV.symm v)
      refine ⟨t, ?_⟩
      have hmap := sumStep_iterate_map eV eR p t (Sum.inl (eV.symm v))
      simp only [Sum.map_inl, Equiv.apply_symm_apply] at hmap
      rw [hmap]
      cases hz : (sumStep p)^[t] (Sum.inl (eV.symm v)) <;> simp [hz] at ht ⊢
  let e : {p : V₁ → V₁ ⊕ R₁ // p ∈ Finset.univ.filter (isSumForest (V := V₁) (R := R₁))} ≃
      {q : V₂ → V₂ ⊕ R₂ // q ∈ Finset.univ.filter (isSumForest (V := V₂) (R := R₂))} :=
    { toFun := fun ⟨p, hp⟩ =>
        ⟨fwd p, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact (hiff p).mpr hp⟩
      invFun := fun ⟨q, hq⟩ =>
        ⟨bwd q, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          have hfb : fwd (bwd q) = q := by
            ext v; simp [fwd, bwd]
          exact (hiff (bwd q)).mp (hfb.symm ▸ hq)⟩
      left_inv := fun ⟨p, _⟩ => by
        apply Subtype.ext; ext v; simp [fwd, bwd]
      right_inv := fun ⟨q, _⟩ => by
        apply Subtype.ext; ext v; simp [fwd, bwd] }
  have hcard := Fintype.card_congr e
  simpa only [Fintype.card_coe] using hcard

lemma card_isSumForest_eq_of_card_eq {V₁ R₁ V₂ R₂ : Type*} [Fintype V₁] [Fintype R₁]
    [Fintype V₂] [Fintype R₂] [DecidableEq V₁] [DecidableEq V₂]
    (hV : Fintype.card V₁ = Fintype.card V₂)
    (hR : Fintype.card R₁ = Fintype.card R₂) :
    (Finset.univ.filter (isSumForest (V := V₁) (R := R₁))).card =
      (Finset.univ.filter (isSumForest (V := V₂) (R := R₂))).card :=
  card_isSumForest_congr (Fintype.equivOfCardEq hV) (Fintype.equivOfCardEq hR)

/-! ### Equivalence between `isRootedForest` and `isSumForest` -/

private lemma forestStep_iterate_finSumFinEquiv {m k : ℕ} (p : Fin m → Fin m ⊕ Fin k)
    (t : ℕ) (z : Fin m ⊕ Fin k) :
    (forestStep (fun x => finSumFinEquiv (p x)))^[t] (finSumFinEquiv z) =
      finSumFinEquiv ((sumStep p)^[t] z) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    cases (sumStep p)^[t] z with
    | inl v =>
      simp [finSumFinEquiv_apply_left, forestStep, sumStep, v.isLt]
    | inr r =>
      have hge : ¬ (m + r.val < m) := by omega
      simp [finSumFinEquiv_apply_right, forestStep, sumStep, hge]

lemma card_isRootedForest_eq_card_isSumForest (m k : ℕ) :
    (Finset.univ.filter (isRootedForest (m := m) (k := k))).card =
      (Finset.univ.filter (isSumForest (V := Fin m) (R := Fin k))).card := by
  let fwd : (Fin m → Fin m ⊕ Fin k) → (Fin m → Fin (m + k)) := fun p x => finSumFinEquiv (p x)
  let bwd : (Fin m → Fin (m + k)) → (Fin m → Fin m ⊕ Fin k) := fun q x => finSumFinEquiv.symm (q x)
  have hiff : ∀ p : Fin m → Fin m ⊕ Fin k, isRootedForest (fwd p) ↔ isSumForest p := by
    intro p
    constructor
    · intro hp v
      obtain ⟨t, ht⟩ := hp v
      refine ⟨t, ?_⟩
      have hcast : (⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right m k)⟩ : Fin (m + k)) =
          finSumFinEquiv (Sum.inl v) := by
        ext; simp [finSumFinEquiv_apply_left]
      rw [hcast, forestStep_iterate_finSumFinEquiv] at ht
      cases hz : (sumStep p)^[t] (Sum.inl v) with
      | inl w =>
        rw [hz, finSumFinEquiv_apply_left] at ht
        simp only [Fin.val_castAdd] at ht
        omega
      | inr r => rfl
    · intro hp v
      obtain ⟨t, ht⟩ := hp v
      refine ⟨t, ?_⟩
      have hcast : (⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right m k)⟩ : Fin (m + k)) =
          finSumFinEquiv (Sum.inl v) := by
        ext; simp [finSumFinEquiv_apply_left]
      rw [hcast, forestStep_iterate_finSumFinEquiv]
      cases hz : (sumStep p)^[t] (Sum.inl v) with
      | inl w => rw [hz] at ht; simp at ht
      | inr r =>
        simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]
        omega
  let e : {q : Fin m → Fin (m + k) // q ∈ Finset.univ.filter (isRootedForest (m := m) (k := k))} ≃
      {p : Fin m → Fin m ⊕ Fin k // p ∈ Finset.univ.filter (isSumForest (V := Fin m) (R := Fin k))} :=
    { toFun := fun ⟨q, hq⟩ =>
        ⟨bwd q, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          have hfb : fwd (bwd q) = q := by ext x; simp [fwd, bwd]
          exact (hiff (bwd q)).mp (hfb.symm ▸ hq)⟩
      invFun := fun ⟨p, hp⟩ =>
        ⟨fwd p, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact (hiff p).mpr hp⟩
      left_inv := fun ⟨q, _⟩ => by apply Subtype.ext; ext x; simp [fwd, bwd]
      right_inv := fun ⟨p, _⟩ => by apply Subtype.ext; ext x; simp [fwd, bwd] }
  have hcard := Fintype.card_congr e
  simpa only [Fintype.card_coe] using hcard

/-! ### Base cases and layer-decomposition bijection -/

lemma card_isSumForest_zero_left (k : ℕ) :
    (Finset.univ.filter (isSumForest (V := Fin 0) (R := Fin k))).card = 1 := by
  have hall : Finset.univ.filter (isSumForest (V := Fin 0) (R := Fin k)) = Finset.univ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro v; exact Fin.elim0 v
  rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]

lemma card_isSumForest_zero_right {V : Type*} [Fintype V] [DecidableEq V] (hV : Nonempty V) :
    (Finset.univ.filter (isSumForest (V := V) (R := Fin 0))).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  obtain ⟨v⟩ := hV
  obtain ⟨t, ht⟩ := hp v
  cases hz : (sumStep p)^[t] (Sum.inl v) with
  | inl w => rw [hz] at ht; simp at ht
  | inr r => exact Fin.elim0 r

private def rootChildren {V R : Type*} [Fintype V] (p : V → V ⊕ R) : Finset V :=
  Finset.univ.filter (fun v => (p v).isRight = true)

private lemma card_fiber_rootChildren {m k : ℕ} (S : Finset (Fin m)) :
    ((Finset.univ.filter (isSumForest (V := Fin m) (R := Fin k))).filter
      (fun p => rootChildren p = S)).card =
      k ^ S.card * (Finset.univ.filter (isSumForest (V := ↥Sᶜ) (R := ↥S))).card := by
  let fwdR : ∀ (p : Fin m → Fin m ⊕ Fin k), rootChildren p = S → (↥S → Fin k) :=
    fun p hS ⟨v, hv⟩ =>
      sumGetRight (p v) (by
        have : v ∈ rootChildren p := hS.symm ▸ hv
        exact (Finset.mem_filter.mp this).2)
  let fwdQ : ∀ (p : Fin m → Fin m ⊕ Fin k), rootChildren p = S → (↥Sᶜ → ↥Sᶜ ⊕ ↥S) :=
    fun p hS ⟨v, hv⟩ =>
      let hnot : (p v).isRight = false := by
        have hvn : v ∉ S := Finset.mem_compl.mp hv
        have hvn' : v ∉ rootChildren p := hS.symm ▸ hvn
        have : ¬ ((p v).isRight = true) := fun h => hvn' (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
        cases h : (p v).isRight
        · rfl
        · exact absurd h this
      let w : Fin m := sumGetLeft (p v) hnot
      if hw : w ∈ S then Sum.inr ⟨w, hw⟩ else Sum.inl ⟨w, Finset.mem_compl.mpr hw⟩
  have hfwdQ_forest : ∀ p, isSumForest p → (hS : rootChildren p = S) → isSumForest (fwdQ p hS) := by
    intro p hp hS ⟨x, hx⟩
    have hPex : ∃ t : ℕ, ∃ y ∈ S, (sumStep p)^[t] (Sum.inl x) = Sum.inl y := by
      have hex := hp x
      let t₁ := Nat.find hex
      have ht₁ : ((sumStep p)^[t₁] (Sum.inl x)).isRight = true := Nat.find_spec hex
      have ht₁_pos : 0 < t₁ := by
        by_contra h0
        have : t₁ = 0 := by omega
        rw [this] at ht₁; simp at ht₁
      let t₀ := t₁ - 1
      have ht₀_lt : t₀ < t₁ := by omega
      have hnot : ¬ (((sumStep p)^[t₀] (Sum.inl x)).isRight = true) := Nat.find_min hex ht₀_lt
      cases hz : (sumStep p)^[t₀] (Sum.inl x) with
      | inr r => exact absurd (by simp [hz]) hnot
      | inl y =>
        refine ⟨t₀, y, ?_, hz⟩
        have hstep : (sumStep p)^[t₁] (Sum.inl x) = p y := by
          have : t₁ = t₀ + 1 := by omega
          rw [this, Function.iterate_succ_apply', hz]; rfl
        rw [hstep] at ht₁
        have hy : y ∈ rootChildren p := Finset.mem_filter.mpr ⟨Finset.mem_univ y, ht₁⟩
        exact hS ▸ hy
    let t := Nat.find hPex
    have ht : ∃ y ∈ S, (sumStep p)^[t] (Sum.inl x) = Sum.inl y := Nat.find_spec hPex
    have ht_pos : 0 < t := by
      by_contra h0
      have : t = 0 := by omega
      rw [this] at ht
      obtain ⟨y, hyS, hyx⟩ := ht
      simp only [Function.iterate_zero, id_eq, Sum.inl.injEq] at hyx
      subst hyx
      exact Finset.mem_compl.mp hx hyS
    have hinv : ∀ i ≤ t - 1, ∃ w : ↥Sᶜ,
        (sumStep (fwdQ p hS))^[i] (Sum.inl ⟨x, hx⟩) = Sum.inl w ∧
        (sumStep p)^[i] (Sum.inl x) = Sum.inl w.1 := by
      intro i
      induction i with
      | zero =>
        intro _
        exact ⟨⟨x, hx⟩, rfl, rfl⟩
      | succ i ih =>
        intro hi
        obtain ⟨w, hwq, hwp⟩ := ih (by omega)
        have hwn : w.1 ∉ S := Finset.mem_compl.mp w.2
        have hnotr : (p w.1).isRight = false := by
          have hvn' : w.1 ∉ rootChildren p := hS.symm ▸ hwn
          have : ¬ ((p w.1).isRight = true) := fun h => hvn' (Finset.mem_filter.mpr ⟨Finset.mem_univ w.1, h⟩)
          cases h : (p w.1).isRight
          · rfl
          · exact absurd h this
        let u := sumGetLeft (p w.1) hnotr
        have hpu : p w.1 = Sum.inl u := (sum_inl_getLeft (p w.1) hnotr).symm
        have hp_next : (sumStep p)^[i + 1] (Sum.inl x) = Sum.inl u := by
          rw [Function.iterate_succ_apply', hwp]; exact hpu
        have hun : u ∉ S := by
          intro huS
          exact Nat.find_min hPex (by omega : i + 1 < t) ⟨u, huS, hp_next⟩
        refine ⟨⟨u, Finset.mem_compl.mpr hun⟩, ?_, hp_next⟩
        rw [Function.iterate_succ_apply', hwq]
        simp only [sumStep, fwdQ, u, hun, dite_false]
    obtain ⟨w, hwq, hwp⟩ := hinv (t - 1) (le_refl _)
    obtain ⟨y, hyS, hpy⟩ := ht
    have hpw : p w.1 = Sum.inl y := by
      have : t = (t - 1) + 1 := by omega
      rw [this, Function.iterate_succ_apply', hwp] at hpy
      exact hpy
    refine ⟨t, ?_⟩
    have hqt : (sumStep (fwdQ p hS))^[t] (Sum.inl ⟨x, hx⟩) = Sum.inr ⟨y, hyS⟩ := by
      have : t = (t - 1) + 1 := by omega
      rw [this, Function.iterate_succ_apply', hwq]
      simp only [sumStep, fwdQ]
      have hget : ∀ hnot : (p w.1).isRight = false, sumGetLeft (p w.1) hnot = y := by
        intro hnot
        exact Sum.inl.inj ((sum_inl_getLeft (p w.1) hnot).trans hpw)
      simp only [hget, hyS, dite_true]
    rw [hqt]; rfl
  let bwd : (↥S → Fin k) → (↥Sᶜ → ↥Sᶜ ⊕ ↥S) → (Fin m → Fin m ⊕ Fin k) :=
    fun r q v =>
      if hv : v ∈ S then Sum.inr (r ⟨v, hv⟩)
      else Sum.inl (Sum.elim Subtype.val Subtype.val (q ⟨v, Finset.mem_compl.mpr hv⟩))
  have hbwd_rc : ∀ r q, rootChildren (bwd r q) = S := by
    intro r q
    ext v
    simp only [rootChildren, Finset.mem_filter, Finset.mem_univ, true_and, bwd]
    by_cases hv : v ∈ S <;> simp [hv]
  have hbwd_forest : ∀ r q, isSumForest q → isSumForest (bwd r q) := by
    intro r q hq v
    by_cases hv : v ∈ S
    · refine ⟨1, ?_⟩
      simp [sumStep, bwd, hv]
    · have hvc : v ∈ Sᶜ := Finset.mem_compl.mpr hv
      have hex := hq ⟨v, hvc⟩
      let t := Nat.find hex
      have ht : ((sumStep q)^[t] (Sum.inl ⟨v, hvc⟩)).isRight = true := Nat.find_spec hex
      have hsim : ∀ i ≤ t, (sumStep (bwd r q))^[i] (Sum.inl v) =
          Sum.inl (Sum.elim Subtype.val Subtype.val ((sumStep q)^[i] (Sum.inl ⟨v, hvc⟩))) := by
        intro i
        induction i with
        | zero => intro _; rfl
        | succ i ih =>
          intro hi
          have hnot : ¬ (((sumStep q)^[i] (Sum.inl ⟨v, hvc⟩)).isRight = true) :=
            Nat.find_min hex (by omega)
          have hstep := ih (by omega)
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep]
          cases hqi : (sumStep q)^[i] (Sum.inl ⟨v, hvc⟩) with
          | inr s => rw [hqi] at hnot; exact absurd rfl hnot
          | inl w =>
            have hwn : w.1 ∉ S := Finset.mem_compl.mp w.2
            simp only [Sum.elim_inl, sumStep, bwd, hwn, dite_false]
      have hpt := hsim t (le_refl t)
      cases hqt : (sumStep q)^[t] (Sum.inl ⟨v, hvc⟩) with
      | inl w => rw [hqt] at ht; simp at ht
      | inr s =>
        rw [hqt, Sum.elim_inr] at hpt
        refine ⟨t + 1, ?_⟩
        rw [Function.iterate_succ_apply', hpt]
        simp [sumStep, bwd, s.2]
  let e : {p : Fin m → Fin m ⊕ Fin k //
      p ∈ (Finset.univ.filter (isSumForest (V := Fin m) (R := Fin k))).filter
        (fun p => rootChildren p = S)} ≃
      (↥S → Fin k) ×
        {q : ↥Sᶜ → ↥Sᶜ ⊕ ↥S // q ∈ Finset.univ.filter (isSumForest (V := ↥Sᶜ) (R := ↥S))} :=
    { toFun := fun ⟨p, hp⟩ =>
        have hp' := Finset.mem_filter.mp hp
        have hpf := (Finset.mem_filter.mp hp'.1).2
        have hS := hp'.2
        (fwdR p hS, ⟨fwdQ p hS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfwdQ_forest p hpf hS⟩⟩)
      invFun := fun ⟨r, ⟨q, hq⟩⟩ =>
        ⟨bwd r q, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbwd_forest r q (Finset.mem_filter.mp hq).2⟩,
           hbwd_rc r q⟩⟩
      left_inv := fun ⟨p, hp⟩ => by
        apply Subtype.ext; ext v
        have hS : rootChildren p = S := (Finset.mem_filter.mp hp).2
        by_cases hv : v ∈ S
        · simp only [bwd, hv, dite_true, fwdR]
          exact sum_inr_getRight (p v) _
        · simp only [bwd, hv, dite_false, fwdQ]
          split_ifs with hw
          · simp only [Sum.elim_inr]
            exact sum_inl_getLeft (p v) _
          · simp only [Sum.elim_inl]
            exact sum_inl_getLeft (p v) _
      right_inv := fun ⟨r, ⟨q, hq⟩⟩ => by
        apply Prod.ext
        · funext ⟨v, hv⟩
          have hbv : bwd r q v = Sum.inr (r ⟨v, hv⟩) := by simp [bwd, hv]
          dsimp only [fwdR]
          exact sumGetRight_eq_of_eq_inr _ hbv
        · apply Subtype.ext; ext ⟨v, hv⟩
          have hvn : v ∉ S := Finset.mem_compl.mp hv
          have hbv : bwd r q v = Sum.inl (Sum.elim Subtype.val Subtype.val (q ⟨v, hv⟩)) := by
            simp [bwd, hvn]
          dsimp only [fwdQ]
          rw [sumGetLeft_eq_of_eq_inl _ hbv]
          cases q ⟨v, hv⟩ with
          | inl w =>
            have hwn : w.1 ∉ S := Finset.mem_compl.mp w.2
            simp [hwn]
          | inr s =>
            simp [s.2] }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_fin] at hcard
  exact hcard

/-! ### Cayley–Rényi rooted forest cardinality `abelTerm m k` -/

private lemma sum_finset_card_eq {m : ℕ} (f : ℕ → ℕ) :
    ∑ S : Finset (Fin m), f S.card = ∑ s ∈ Finset.range (m + 1), m.choose s * f s := by
  have h1 := Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin m))) f
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h1
  simpa only [smul_eq_mul] using h1

private def numSumForest (m k : ℕ) : ℕ :=
  (Finset.univ.filter (isSumForest (V := Fin m) (R := Fin k))).card

lemma card_isSumForest_eq_abelTerm (m k : ℕ) :
    (Finset.univ.filter (isSumForest (V := Fin m) (R := Fin k))).card = abelTerm m k := by
  change numSumForest m k = abelTerm m k
  induction m using Nat.strong_induction_on generalizing k with
  | h m ih =>
    cases m with
    | zero =>
      simpa [numSumForest, abelTerm] using card_isSumForest_zero_left k
    | succ m' =>
      have hdecomp :
          numSumForest (m' + 1) k =
            ∑ S : Finset (Fin (m' + 1)),
              ((Finset.univ.filter (isSumForest (V := Fin (m' + 1)) (R := Fin k))).filter
                (fun p => rootChildren p = S)).card := by
        unfold numSumForest
        rw [Finset.card_eq_sum_card_fiberwise (f := rootChildren) (t := Finset.univ)]
        intro p _; exact Finset.mem_univ _
      rw [hdecomp]
      have hterm : ∀ S : Finset (Fin (m' + 1)),
          ((Finset.univ.filter (isSumForest (V := Fin (m' + 1)) (R := Fin k))).filter
            (fun p => rootChildren p = S)).card =
            k ^ S.card * numSumForest (m' + 1 - S.card) S.card := by
        intro S
        rw [card_fiber_rootChildren S]
        congr 1
        exact card_isSumForest_eq_of_card_eq
          (by rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, Fintype.card_fin])
          (by rw [Fintype.card_coe, Fintype.card_fin])
      simp_rw [hterm]
      rw [sum_finset_card_eq (fun s => k ^ s * numSumForest (m' + 1 - s) s), Finset.sum_range_succ']
      have hzero : numSumForest (m' + 1 - 0) 0 = 0 :=
        card_isSumForest_zero_right ⟨⟨0, Nat.succ_pos m'⟩⟩
      rw [hzero, mul_zero, mul_zero, add_zero]
      have hih_sum : ∀ j ∈ Finset.range (m' + 1),
          (m' + 1).choose (j + 1) * (k ^ (j + 1) * numSumForest (m' + 1 - (j + 1)) (j + 1)) =
            k * (k ^ j * (m' + 1) ^ (m' - j) * m'.choose j) := by
        intro j hj
        have hjm : j ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hlt : m' + 1 - (j + 1) < m' + 1 := by omega
        rw [ih _ hlt (j + 1)]
        by_cases hjeq : j = m'
        · subst hjeq
          simp [abelTerm, Nat.choose_self, pow_succ']
        · have hsub_eq : m' + 1 - (j + 1) = m' - j := by omega
          rw [hsub_eq]
          have hne0 : m' - j ≠ 0 := by omega
          simp only [abelTerm, hne0, ite_false]
          have hadd : j + 1 + (m' - j) = m' + 1 := by omega
          rw [hadd]
          have hchoose : (m' + 1).choose (j + 1) * (j + 1) = (m' + 1) * m'.choose j :=
            (Nat.add_one_mul_choose_eq m' j).symm
          have hexp : (m' + 1) * (m' + 1) ^ (m' - j - 1) = (m' + 1) ^ (m' - j) := by
            have hsub1 : m' - j = (m' - j - 1) + 1 := by omega
            conv_rhs => rw [hsub1, pow_succ']
          calc (m' + 1).choose (j + 1) * (k ^ (j + 1) * ((j + 1) * (m' + 1) ^ (m' - j - 1)))
              = ((m' + 1).choose (j + 1) * (j + 1)) * k ^ (j + 1) * (m' + 1) ^ (m' - j - 1) := by ring
            _ = ((m' + 1) * m'.choose j) * (k * k ^ j) * (m' + 1) ^ (m' - j - 1) := by
                rw [hchoose, pow_succ']
            _ = k * (k ^ j * ((m' + 1) * (m' + 1) ^ (m' - j - 1)) * m'.choose j) := by ring
            _ = k * (k ^ j * (m' + 1) ^ (m' - j) * m'.choose j) := by rw [hexp]
      have hbin : (k + (m' + 1)) ^ m' =
          ∑ i ∈ Finset.range (m' + 1), k ^ i * (m' + 1) ^ (m' - i) * m'.choose i := by
        simpa only [Nat.cast_id] using add_pow k (m' + 1) m'
      rw [Finset.sum_congr rfl hih_sum, ← Finset.mul_sum, ← hbin]
      simp [abelTerm]

lemma card_isRootedForest_eq_abelTerm (m k : ℕ) :
    (Finset.univ.filter (isRootedForest (m := m) (k := k))).card = abelTerm m k := by
  rw [card_isRootedForest_eq_card_isSumForest, card_isSumForest_eq_abelTerm]

lemma card_isRootedForest_cayley (n : ℕ) (hn : 1 ≤ n) :
    (Finset.univ.filter (isRootedForest (m := n - 1) (k := 1))).card = n ^ (n - 2) := by
  rw [card_isRootedForest_eq_abelTerm]
  by_cases hn1 : n = 1
  · subst hn1; simp [abelTerm]
  · have hne : n - 1 ≠ 0 := by omega
    have hadd : 1 + (n - 1) = n := by omega
    have hsub : n - 1 - 1 = n - 2 := by omega
    simp [abelTerm, hne, hadd, hsub]

/-! ### Combinatorial proof of Abel's binomial identity -/

private def forestRoot {V R : Type*} (p : V → V ⊕ R) (hp : isSumForest p) (v : V) : R :=
  sumGetRight ((sumStep p)^[Nat.find (hp v)] (Sum.inl v)) (Nat.find_spec (hp v))

private lemma sumStep_iterate_forestRoot {V R : Type*} (p : V → V ⊕ R) (hp : isSumForest p)
    (v : V) {t : ℕ} (ht : ((sumStep p)^[t] (Sum.inl v)).isRight = true) :
    (sumStep p)^[t] (Sum.inl v) = Sum.inr (forestRoot p hp v) := by
  rw [sumStep_iterate_eq_of_both_isRight p ht (Nat.find_spec (hp v))]
  exact (sum_inr_getRight _ _).symm

private lemma forestRoot_step_eq {V R : Type*} (p : V → V ⊕ R) (hp : isSumForest p)
    {v w : V} (hvw : p v = Sum.inl w) :
    forestRoot p hp v = forestRoot p hp w := by
  let t := Nat.find (hp w)
  have htw : ((sumStep p)^[t] (Sum.inl w)).isRight = true := Nat.find_spec (hp w)
  have htv : (sumStep p)^[t + 1] (Sum.inl v) = (sumStep p)^[t] (Sum.inl w) := by
    rw [Function.iterate_succ_apply]; exact congrArg ((sumStep p)^[t]) hvw
  have h1 := sumStep_iterate_forestRoot p hp v (htv.symm ▸ htw)
  have h2 := sumStep_iterate_forestRoot p hp w htw
  rw [htv, h2] at h1
  exact Sum.inr.inj h1.symm

private lemma forestRoot_inr_eq {V R : Type*} (p : V → V ⊕ R) (hp : isSumForest p)
    {v : V} {r : R} (hvr : p v = Sum.inr r) :
    forestRoot p hp v = r := by
  have h1 : (sumStep p)^[1] (Sum.inl v) = Sum.inr r := hvr
  have h2 := sumStep_iterate_forestRoot p hp v (by rw [h1]; rfl)
  rw [h1] at h2
  exact Sum.inr.inj h2.symm

private lemma card_fiber_leftRoots {m x y : ℕ} (A : Finset (Fin m)) :
    ((Finset.univ.filter (isSumForest (V := Fin m) (R := Fin x ⊕ Fin y))).filter
      (fun p => ∃ hp : isSumForest p,
        Finset.univ.filter (fun v => (forestRoot p hp v).isLeft = true) = A)).card =
      abelTerm A.card x * abelTerm (m - A.card) y := by
  have hmemA : ∀ (p : Fin m → Fin m ⊕ (Fin x ⊕ Fin y)) (hp : isSumForest p),
      Finset.univ.filter (fun v => (forestRoot p hp v).isLeft = true) = A →
      ∀ v : Fin m, v ∈ A ↔ (forestRoot p hp v).isLeft = true := by
    intro p hp hA v
    rw [← hA]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  let fwd1 : ∀ (p : Fin m → Fin m ⊕ (Fin x ⊕ Fin y)) (hp : isSumForest p),
      Finset.univ.filter (fun v => (forestRoot p hp v).isLeft = true) = A →
      (↥A → ↥A ⊕ Fin x) :=
    fun p hp hA ⟨v, hv⟩ =>
      match h : p v with
      | Sum.inl w =>
        have hw : w ∈ A := by
          rw [hmemA p hp hA w, ← forestRoot_step_eq p hp h]
          exact (hmemA p hp hA v).mp hv
        Sum.inl ⟨w, hw⟩
      | Sum.inr (Sum.inl a) => Sum.inr a
      | Sum.inr (Sum.inr b) =>
        absurd (forestRoot_inr_eq p hp h ▸ (hmemA p hp hA v).mp hv) (by simp)
  let fwd2 : ∀ (p : Fin m → Fin m ⊕ (Fin x ⊕ Fin y)) (hp : isSumForest p),
      Finset.univ.filter (fun v => (forestRoot p hp v).isLeft = true) = A →
      (↥Aᶜ → ↥Aᶜ ⊕ Fin y) :=
    fun p hp hA ⟨v, hv⟩ =>
      have hvn : v ∉ A := Finset.mem_compl.mp hv
      match h : p v with
      | Sum.inl w =>
        have hwn : w ∉ A := by
          intro hwA
          apply hvn
          rw [hmemA p hp hA v, forestRoot_step_eq p hp h]
          exact (hmemA p hp hA w).mp hwA
        Sum.inl ⟨w, Finset.mem_compl.mpr hwn⟩
      | Sum.inr (Sum.inr b) => Sum.inr b
      | Sum.inr (Sum.inl a) =>
        absurd ((hmemA p hp hA v).mpr (by rw [forestRoot_inr_eq p hp h]; rfl)) hvn
  have hfwd1_forest : ∀ p hp hA, isSumForest (fwd1 p hp hA) := by
    intro p hp hA ⟨v, hv⟩
    have hsim : ∀ t : ℕ, (sumStep p)^[t] (Sum.inl v) =
        Sum.map Subtype.val Sum.inl ((sumStep (fwd1 p hp hA))^[t] (Sum.inl ⟨v, hv⟩)) := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        cases (sumStep (fwd1 p hp hA))^[t] (Sum.inl ⟨v, hv⟩) with
        | inr a => rfl
        | inl w =>
          simp only [Sum.map_inl, sumStep, fwd1]
          split
          next hpw => exact hpw
          next a hpw => exact hpw
          next b hpw =>
            exact absurd (forestRoot_inr_eq p hp hpw ▸ (hmemA p hp hA w.1).mp w.2) (by simp)
    obtain ⟨t, ht⟩ := hp v
    refine ⟨t, ?_⟩
    rw [hsim t] at ht
    cases h : (sumStep (fwd1 p hp hA))^[t] (Sum.inl ⟨v, hv⟩) <;> simp [h] at ht ⊢
  have hfwd2_forest : ∀ p hp hA, isSumForest (fwd2 p hp hA) := by
    intro p hp hA ⟨v, hv⟩
    have hsim : ∀ t : ℕ, (sumStep p)^[t] (Sum.inl v) =
        Sum.map Subtype.val Sum.inr ((sumStep (fwd2 p hp hA))^[t] (Sum.inl ⟨v, hv⟩)) := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        cases (sumStep (fwd2 p hp hA))^[t] (Sum.inl ⟨v, hv⟩) with
        | inr b => rfl
        | inl w =>
          simp only [Sum.map_inl, sumStep, fwd2]
          split
          next hpw => exact hpw
          next b hpw => exact hpw
          next a hpw =>
            exact absurd ((hmemA p hp hA w.1).mpr (by rw [forestRoot_inr_eq p hp hpw]; rfl))
              (Finset.mem_compl.mp w.2)
    obtain ⟨t, ht⟩ := hp v
    refine ⟨t, ?_⟩
    rw [hsim t] at ht
    cases h : (sumStep (fwd2 p hp hA))^[t] (Sum.inl ⟨v, hv⟩) <;> simp [h] at ht ⊢
  let bwd : (↥A → ↥A ⊕ Fin x) → (↥Aᶜ → ↥Aᶜ ⊕ Fin y) → (Fin m → Fin m ⊕ (Fin x ⊕ Fin y)) :=
    fun p₁ p₂ v =>
      if hv : v ∈ A then Sum.map Subtype.val Sum.inl (p₁ ⟨v, hv⟩)
      else Sum.map Subtype.val Sum.inr (p₂ ⟨v, Finset.mem_compl.mpr hv⟩)
  have hbwd_sim1 : ∀ p₁ p₂ (v : ↥A) (t : ℕ),
      (sumStep (bwd p₁ p₂))^[t] (Sum.inl v.1) =
        Sum.map Subtype.val Sum.inl ((sumStep p₁)^[t] (Sum.inl v)) := by
    intro p₁ p₂ v t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      cases (sumStep p₁)^[t] (Sum.inl v) with
      | inr a => rfl
      | inl w => simp [sumStep, bwd, w.2]
  have hbwd_sim2 : ∀ p₁ p₂ (v : ↥Aᶜ) (t : ℕ),
      (sumStep (bwd p₁ p₂))^[t] (Sum.inl v.1) =
        Sum.map Subtype.val Sum.inr ((sumStep p₂)^[t] (Sum.inl v)) := by
    intro p₁ p₂ v t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      cases (sumStep p₂)^[t] (Sum.inl v) with
      | inr b => rfl
      | inl w => simp [sumStep, bwd, Finset.mem_compl.mp w.2]
  have hbwd_forest : ∀ p₁ p₂, isSumForest p₁ → isSumForest p₂ → isSumForest (bwd p₁ p₂) := by
    intro p₁ p₂ h1 h2 v
    by_cases hv : v ∈ A
    · obtain ⟨t, ht⟩ := h1 ⟨v, hv⟩
      refine ⟨t, ?_⟩
      rw [hbwd_sim1 p₁ p₂ ⟨v, hv⟩ t]
      cases h : (sumStep p₁)^[t] (Sum.inl ⟨v, hv⟩) <;> simp [h] at ht ⊢
    · obtain ⟨t, ht⟩ := h2 ⟨v, Finset.mem_compl.mpr hv⟩
      refine ⟨t, ?_⟩
      rw [hbwd_sim2 p₁ p₂ ⟨v, Finset.mem_compl.mpr hv⟩ t]
      cases h : (sumStep p₂)^[t] (Sum.inl ⟨v, Finset.mem_compl.mpr hv⟩) <;> simp [h] at ht ⊢
  have hbwd_set : ∀ p₁ p₂ (h1 : isSumForest p₁) (h2 : isSumForest p₂),
      Finset.univ.filter (fun v => (forestRoot (bwd p₁ p₂) (hbwd_forest p₁ p₂ h1 h2) v).isLeft = true) = A := by
    intro p₁ p₂ h1 h2
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hv : v ∈ A
    · simp only [hv, iff_true]
      obtain ⟨t, ht⟩ := h1 ⟨v, hv⟩
      cases hq : (sumStep p₁)^[t] (Sum.inl ⟨v, hv⟩) with
      | inl w => rw [hq] at ht; simp at ht
      | inr a =>
        have hstep : (sumStep (bwd p₁ p₂))^[t] (Sum.inl v) = Sum.inr (Sum.inl a) := by
          rw [hbwd_sim1 p₁ p₂ ⟨v, hv⟩ t, hq]; rfl
        have hroot := sumStep_iterate_forestRoot (bwd p₁ p₂) (hbwd_forest p₁ p₂ h1 h2) v (by rw [hstep]; rfl)
        rw [hstep] at hroot
        have ha : forestRoot (bwd p₁ p₂) (hbwd_forest p₁ p₂ h1 h2) v = Sum.inl a := (Sum.inr.inj hroot).symm
        rw [ha]; rfl
    · simp only [hv, iff_false]
      obtain ⟨t, ht⟩ := h2 ⟨v, Finset.mem_compl.mpr hv⟩
      cases hq : (sumStep p₂)^[t] (Sum.inl ⟨v, Finset.mem_compl.mpr hv⟩) with
      | inl w => rw [hq] at ht; simp at ht
      | inr b =>
        have hstep : (sumStep (bwd p₁ p₂))^[t] (Sum.inl v) = Sum.inr (Sum.inr b) := by
          rw [hbwd_sim2 p₁ p₂ ⟨v, Finset.mem_compl.mpr hv⟩ t, hq]; rfl
        have hroot := sumStep_iterate_forestRoot (bwd p₁ p₂) (hbwd_forest p₁ p₂ h1 h2) v (by rw [hstep]; rfl)
        rw [hstep] at hroot
        have hb : forestRoot (bwd p₁ p₂) (hbwd_forest p₁ p₂ h1 h2) v = Sum.inr b := (Sum.inr.inj hroot).symm
        rw [hb]; simp
  let e : {p : Fin m → Fin m ⊕ (Fin x ⊕ Fin y) //
      p ∈ (Finset.univ.filter (isSumForest (V := Fin m) (R := Fin x ⊕ Fin y))).filter
        (fun p => ∃ hp : isSumForest p,
          Finset.univ.filter (fun v => (forestRoot p hp v).isLeft = true) = A)} ≃
      {p₁ : ↥A → ↥A ⊕ Fin x // p₁ ∈ Finset.univ.filter (isSumForest (V := ↥A) (R := Fin x))} ×
      {p₂ : ↥Aᶜ → ↥Aᶜ ⊕ Fin y // p₂ ∈ Finset.univ.filter (isSumForest (V := ↥Aᶜ) (R := Fin y))} :=
    { toFun := fun ⟨p, hp⟩ =>
        have hmem := (Finset.mem_filter.mp hp).2
        have hpf : isSumForest p := hmem.choose
        have hA : Finset.univ.filter (fun v => (forestRoot p hpf v).isLeft = true) = A := hmem.choose_spec
        (⟨fwd1 p hpf hA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfwd1_forest p hpf hA⟩⟩,
         ⟨fwd2 p hpf hA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfwd2_forest p hpf hA⟩⟩)
      invFun := fun ⟨⟨p₁, h1⟩, ⟨p₂, h2⟩⟩ =>
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        ⟨bwd p₁ p₂, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbwd_forest p₁ p₂ h1' h2'⟩,
           ⟨hbwd_forest p₁ p₂ h1' h2', hbwd_set p₁ p₂ h1' h2'⟩⟩⟩
      left_inv := fun ⟨p, hp⟩ => by
        apply Subtype.ext; ext v
        have hmem := (Finset.mem_filter.mp hp).2
        have hpf : isSumForest p := hmem.choose
        have hA : Finset.univ.filter (fun v => (forestRoot p hpf v).isLeft = true) = A := hmem.choose_spec
        by_cases hv : v ∈ A
        · simp only [bwd, hv, dite_true, fwd1]
          split
          next w hpw => exact hpw.symm
          next a hpw => exact hpw.symm
          next b hpw =>
            exact absurd (forestRoot_inr_eq p hpf hpw ▸ (hmemA p hpf hA v).mp hv) (by simp)
        · simp only [bwd, hv, dite_false, fwd2]
          split
          next w hpw => exact hpw.symm
          next b hpw => exact hpw.symm
          next a hpw =>
            exact absurd ((hmemA p hpf hA v).mpr (by rw [forestRoot_inr_eq p hpf hpw]; rfl)) hv
      right_inv := fun ⟨⟨p₁, h1⟩, ⟨p₂, h2⟩⟩ => by
        apply Prod.ext
        · apply Subtype.ext; ext ⟨v, hv⟩
          simp only [fwd1]
          split
          next w hpw =>
            simp only [bwd, hv, dite_true] at hpw
            cases hp1 : p₁ ⟨v, hv⟩ with
            | inl u =>
              rw [hp1] at hpw; simp only [Sum.map_inl, Sum.inl.injEq] at hpw
              subst hpw; rfl
            | inr a => rw [hp1] at hpw; simp at hpw
          next a hpw =>
            simp only [bwd, hv, dite_true] at hpw
            cases hp1 : p₁ ⟨v, hv⟩ with
            | inl u => rw [hp1] at hpw; simp at hpw
            | inr a' =>
              rw [hp1] at hpw; simp only [Sum.map_inr, Sum.inr.injEq, Sum.inl.injEq] at hpw
              subst hpw; rfl
          next b hpw =>
            simp only [bwd, hv, dite_true] at hpw
            cases hp1 : p₁ ⟨v, hv⟩ <;> simp [hp1] at hpw
        · apply Subtype.ext; ext ⟨v, hv⟩
          have hvn : v ∉ A := Finset.mem_compl.mp hv
          simp only [fwd2]
          split
          next w hpw =>
            simp only [bwd, hvn, dite_false] at hpw
            cases hp2 : p₂ ⟨v, hv⟩ with
            | inl u =>
              rw [hp2] at hpw; simp only [Sum.map_inl, Sum.inl.injEq] at hpw
              subst hpw; rfl
            | inr b => rw [hp2] at hpw; simp at hpw
          next b hpw =>
            simp only [bwd, hvn, dite_false] at hpw
            cases hp2 : p₂ ⟨v, hv⟩ with
            | inl u => rw [hp2] at hpw; simp at hpw
            | inr b' =>
              rw [hp2] at hpw; simp only [Sum.map_inr, Sum.inr.injEq, Sum.inr.injEq] at hpw
              subst hpw; rfl
          next a hpw =>
            simp only [bwd, hvn, dite_false] at hpw
            cases hp2 : p₂ ⟨v, hv⟩ <;> simp [hp2] at hpw }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe] at hcard
  rw [hcard]
  have h1 : (Finset.univ.filter (isSumForest (V := ↥A) (R := Fin x))).card = abelTerm A.card x :=
    (card_isSumForest_eq_of_card_eq (V₂ := Fin A.card) (R₂ := Fin x) (by simp) rfl).trans
      (card_isSumForest_eq_abelTerm A.card x)
  have h2 : (Finset.univ.filter (isSumForest (V := ↥Aᶜ) (R := Fin y))).card = abelTerm (m - A.card) y :=
    (card_isSumForest_eq_of_card_eq (V₂ := Fin (m - A.card)) (R₂ := Fin y)
      (by rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, Fintype.card_fin]) rfl).trans
      (card_isSumForest_eq_abelTerm (m - A.card) y)
  rw [h1, h2]

lemma abel_binomial_identity (m x y : ℕ) :
    ∑ j ∈ Finset.range (m + 1), m.choose j * abelTerm j x * abelTerm (m - j) y =
      abelTerm m (x + y) := by
  have htotal :
      (Finset.univ.filter (isSumForest (V := Fin m) (R := Fin x ⊕ Fin y))).card =
        abelTerm m (x + y) :=
    (card_isSumForest_eq_of_card_eq (V₂ := Fin m) (R₂ := Fin (x + y)) rfl (by simp)).trans
      (card_isSumForest_eq_abelTerm m (x + y))
  rw [← htotal]
  let leftOf : (Fin m → Fin m ⊕ (Fin x ⊕ Fin y)) → Finset (Fin m) := fun p =>
    if hp : isSumForest p then Finset.univ.filter (fun v => (forestRoot p hp v).isLeft = true) else ∅
  have hdecomp :
      (Finset.univ.filter (isSumForest (V := Fin m) (R := Fin x ⊕ Fin y))).card =
        ∑ A : Finset (Fin m),
          ((Finset.univ.filter (isSumForest (V := Fin m) (R := Fin x ⊕ Fin y))).filter
            (fun p => leftOf p = A)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := leftOf) (t := Finset.univ)]
    intro p _; exact Finset.mem_univ _
  rw [hdecomp]
  have hfib : ∀ A : Finset (Fin m),
      ((Finset.univ.filter (isSumForest (V := Fin m) (R := Fin x ⊕ Fin y))).filter
        (fun p => leftOf p = A)).card = abelTerm A.card x * abelTerm (m - A.card) y := by
    intro A
    rw [← card_fiber_leftRoots (m := m) (x := x) (y := y) A]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, leftOf]
    constructor
    · rintro ⟨hp, hA⟩
      refine ⟨hp, hp, ?_⟩
      simpa [hp] using hA
    · rintro ⟨hp, _, hA⟩
      refine ⟨hp, ?_⟩
      simpa [hp] using hA
  simp_rw [hfib]
  rw [sum_finset_card_eq (fun j => abelTerm j x * abelTerm (m - j) y)]
  refine Finset.sum_congr rfl fun j _ => by ring

/-! ### Abel Form II and DP normalization identities -/

private def hitsLeft {m x y : ℕ} (p : Fin m → Fin m ⊕ (Fin x ⊕ Fin y)) : Finset (Fin m) :=
  Finset.univ.filter (fun v => ∃ t : ℕ, ∃ a : Fin x, (sumStep p)^[t] (Sum.inl v) = Sum.inr (Sum.inl a))

private lemma card_fiber_hitsLeft {m x y : ℕ} (A : Finset (Fin m)) :
    (Finset.univ.filter (fun p : Fin m → Fin m ⊕ (Fin x ⊕ Fin y) => hitsLeft p = A)).card =
      abelTerm A.card x * (m - A.card + y) ^ (m - A.card) := by
  have hmemA : ∀ (p : Fin m → Fin m ⊕ (Fin x ⊕ Fin y)), hitsLeft p = A →
      ∀ v : Fin m, v ∈ A ↔ ∃ t : ℕ, ∃ a : Fin x, (sumStep p)^[t] (Sum.inl v) = Sum.inr (Sum.inl a) := by
    intro p hA v
    rw [← hA]
    simp only [hitsLeft, Finset.mem_filter, Finset.mem_univ, true_and]
  let fwd1 : ∀ (p : Fin m → Fin m ⊕ (Fin x ⊕ Fin y)), hitsLeft p = A → (↥A → ↥A ⊕ Fin x) :=
    fun p hA ⟨v, hv⟩ =>
      match h : p v with
      | Sum.inl w =>
        have hw : w ∈ A := by
          obtain ⟨t, a, hta⟩ := (hmemA p hA v).mp hv
          cases t with
          | zero => simp at hta
          | succ t' =>
            rw [Function.iterate_succ_apply] at hta
            have : (sumStep p)^[t'] (Sum.inl w) = Sum.inr (Sum.inl a) := h ▸ hta
            exact (hmemA p hA w).mpr ⟨t', a, this⟩
        Sum.inl ⟨w, hw⟩
      | Sum.inr (Sum.inl a) => Sum.inr a
      | Sum.inr (Sum.inr b) =>
        False.elim (by
          obtain ⟨t, a, hta⟩ := (hmemA p hA v).mp hv
          cases t with
          | zero => simp at hta
          | succ t' =>
            rw [Function.iterate_succ_apply] at hta
            change (sumStep p)^[t'] (p v) = Sum.inr (Sum.inl a) at hta
            rw [h, sumStep_iterate_inr] at hta
            simp at hta)
  let fwd2 : ∀ (p : Fin m → Fin m ⊕ (Fin x ⊕ Fin y)), hitsLeft p = A → (↥Aᶜ → ↥Aᶜ ⊕ Fin y) :=
    fun p hA ⟨v, hv⟩ =>
      have hvn : v ∉ A := Finset.mem_compl.mp hv
      match h : p v with
      | Sum.inl w =>
        have hwn : w ∉ A := by
          intro hwA
          obtain ⟨t, a, hta⟩ := (hmemA p hA w).mp hwA
          apply hvn
          refine (hmemA p hA v).mpr ⟨t + 1, a, ?_⟩
          rw [Function.iterate_succ_apply]
          change (sumStep p)^[t] (p v) = Sum.inr (Sum.inl a)
          rw [h]; exact hta
        Sum.inl ⟨w, Finset.mem_compl.mpr hwn⟩
      | Sum.inr (Sum.inr b) => Sum.inr b
      | Sum.inr (Sum.inl a) =>
        False.elim (hvn ((hmemA p hA v).mpr ⟨1, a, h⟩))
  have hfwd1_forest : ∀ p hA, isSumForest (fwd1 p hA) := by
    intro p hA ⟨v, hv⟩
    have hsim : ∀ t : ℕ, (sumStep p)^[t] (Sum.inl v) =
        Sum.map Subtype.val Sum.inl ((sumStep (fwd1 p hA))^[t] (Sum.inl ⟨v, hv⟩)) := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        cases (sumStep (fwd1 p hA))^[t] (Sum.inl ⟨v, hv⟩) with
        | inr a => rfl
        | inl w =>
          simp only [Sum.map_inl, sumStep, fwd1]
          split
          next hpw => exact hpw
          next a hpw => exact hpw
          next b hpw =>
            obtain ⟨t', a', hta'⟩ := (hmemA p hA w.1).mp w.2
            cases t' with
            | zero => simp at hta'
            | succ t'' =>
              rw [Function.iterate_succ_apply] at hta'
              change (sumStep p)^[t''] (p w.1) = Sum.inr (Sum.inl a') at hta'
              rw [hpw, sumStep_iterate_inr] at hta'
              simp at hta'
    obtain ⟨t, a, hta⟩ := (hmemA p hA v).mp hv
    refine ⟨t, ?_⟩
    rw [hsim t] at hta
    cases h : (sumStep (fwd1 p hA))^[t] (Sum.inl ⟨v, hv⟩) <;> simp [h] at hta ⊢
  let bwd : (↥A → ↥A ⊕ Fin x) → (↥Aᶜ → ↥Aᶜ ⊕ Fin y) → (Fin m → Fin m ⊕ (Fin x ⊕ Fin y)) :=
    fun p₁ p₂ v =>
      if hv : v ∈ A then Sum.map Subtype.val Sum.inl (p₁ ⟨v, hv⟩)
      else Sum.map Subtype.val Sum.inr (p₂ ⟨v, Finset.mem_compl.mpr hv⟩)
  have hbwd_sim1 : ∀ p₁ p₂ (v : ↥A) (t : ℕ),
      (sumStep (bwd p₁ p₂))^[t] (Sum.inl v.1) =
        Sum.map Subtype.val Sum.inl ((sumStep p₁)^[t] (Sum.inl v)) := by
    intro p₁ p₂ v t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      cases (sumStep p₁)^[t] (Sum.inl v) with
      | inr a => rfl
      | inl w => simp [sumStep, bwd, w.2]
  have hbwd_sim2 : ∀ p₁ p₂ (v : ↥Aᶜ) (t : ℕ),
      (sumStep (bwd p₁ p₂))^[t] (Sum.inl v.1) =
        Sum.map Subtype.val Sum.inr ((sumStep p₂)^[t] (Sum.inl v)) := by
    intro p₁ p₂ v t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      cases (sumStep p₂)^[t] (Sum.inl v) with
      | inr b => rfl
      | inl w => simp [sumStep, bwd, Finset.mem_compl.mp w.2]
  have hbwd_hits : ∀ p₁ p₂, isSumForest p₁ → hitsLeft (bwd p₁ p₂) = A := by
    intro p₁ p₂ h1
    ext v
    simp only [hitsLeft, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hv : v ∈ A
    · simp only [hv, iff_true]
      obtain ⟨t, ht⟩ := h1 ⟨v, hv⟩
      cases hq : (sumStep p₁)^[t] (Sum.inl ⟨v, hv⟩) with
      | inl w => rw [hq] at ht; simp at ht
      | inr a =>
        refine ⟨t, a, ?_⟩
        rw [hbwd_sim1 p₁ p₂ ⟨v, hv⟩ t, hq]; rfl
    · simp only [hv, iff_false]
      rintro ⟨t, a, hta⟩
      rw [hbwd_sim2 p₁ p₂ ⟨v, Finset.mem_compl.mpr hv⟩ t] at hta
      cases hq : (sumStep p₂)^[t] (Sum.inl ⟨v, Finset.mem_compl.mpr hv⟩) with
      | inl w => rw [hq] at hta; simp at hta
      | inr b => rw [hq] at hta; simp at hta
  let e : {p : Fin m → Fin m ⊕ (Fin x ⊕ Fin y) //
      p ∈ Finset.univ.filter (fun p => hitsLeft p = A)} ≃
      {p₁ : ↥A → ↥A ⊕ Fin x // p₁ ∈ Finset.univ.filter (isSumForest (V := ↥A) (R := Fin x))} ×
      (↥Aᶜ → ↥Aᶜ ⊕ Fin y) :=
    { toFun := fun ⟨p, hp⟩ =>
        have hA : hitsLeft p = A := (Finset.mem_filter.mp hp).2
        (⟨fwd1 p hA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfwd1_forest p hA⟩⟩, fwd2 p hA)
      invFun := fun ⟨⟨p₁, h1⟩, p₂⟩ =>
        ⟨bwd p₁ p₂, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hbwd_hits p₁ p₂ (Finset.mem_filter.mp h1).2⟩⟩
      left_inv := fun ⟨p, hp⟩ => by
        apply Subtype.ext; ext v
        have hA : hitsLeft p = A := (Finset.mem_filter.mp hp).2
        by_cases hv : v ∈ A
        · simp only [bwd, hv, dite_true, fwd1]
          split
          next w hpw => exact hpw.symm
          next a hpw => exact hpw.symm
          next b hpw =>
            obtain ⟨t, a, hta⟩ := (hmemA p hA v).mp hv
            cases t with
            | zero => simp at hta
            | succ t' =>
              rw [Function.iterate_succ_apply] at hta
              change (sumStep p)^[t'] (p v) = Sum.inr (Sum.inl a) at hta
              rw [hpw, sumStep_iterate_inr] at hta
              simp at hta
        · simp only [bwd, hv, dite_false, fwd2]
          split
          next w hpw => exact hpw.symm
          next b hpw => exact hpw.symm
          next a hpw => exact absurd ((hmemA p hA v).mpr ⟨1, a, hpw⟩) hv
      right_inv := fun ⟨⟨p₁, h1⟩, p₂⟩ => by
        apply Prod.ext
        · apply Subtype.ext; ext ⟨v, hv⟩
          simp only [fwd1]
          split
          next w hpw =>
            simp only [bwd, hv, dite_true] at hpw
            cases hp1 : p₁ ⟨v, hv⟩ with
            | inl u =>
              rw [hp1] at hpw; simp only [Sum.map_inl, Sum.inl.injEq] at hpw
              subst hpw; rfl
            | inr a => rw [hp1] at hpw; simp at hpw
          next a hpw =>
            simp only [bwd, hv, dite_true] at hpw
            cases hp1 : p₁ ⟨v, hv⟩ with
            | inl u => rw [hp1] at hpw; simp at hpw
            | inr a' =>
              rw [hp1] at hpw; simp only [Sum.map_inr, Sum.inr.injEq, Sum.inl.injEq] at hpw
              subst hpw; rfl
          next b hpw =>
            simp only [bwd, hv, dite_true] at hpw
            cases hp1 : p₁ ⟨v, hv⟩ <;> simp [hp1] at hpw
        · ext ⟨v, hv⟩
          have hvn : v ∉ A := Finset.mem_compl.mp hv
          simp only [fwd2]
          split
          next w hpw =>
            simp only [bwd, hvn, dite_false] at hpw
            cases hp2 : p₂ ⟨v, hv⟩ with
            | inl u =>
              rw [hp2] at hpw; simp only [Sum.map_inl, Sum.inl.injEq] at hpw
              subst hpw; rfl
            | inr b => rw [hp2] at hpw; simp at hpw
          next b hpw =>
            simp only [bwd, hvn, dite_false] at hpw
            cases hp2 : p₂ ⟨v, hv⟩ with
            | inl u => rw [hp2] at hpw; simp at hpw
            | inr b' =>
              rw [hp2] at hpw; simp only [Sum.map_inr, Sum.inr.injEq, Sum.inr.injEq] at hpw
              subst hpw; rfl
          next a hpw =>
            simp only [bwd, hvn, dite_false] at hpw
            cases hp2 : p₂ ⟨v, hv⟩ <;> simp [hp2] at hpw }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
    Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, Finset.card_compl, Fintype.card_fin] at hcard
  rw [hcard]
  congr 1
  exact (card_isSumForest_eq_of_card_eq (V₂ := Fin A.card) (R₂ := Fin x) (by simp) rfl).trans
    (card_isSumForest_eq_abelTerm A.card x)

lemma abel_form_two (m x y : ℕ) :
    ∑ j ∈ Finset.range (m + 1), m.choose j * abelTerm j x * (m - j + y) ^ (m - j) =
      (m + x + y) ^ m := by
  have htotal : Fintype.card (Fin m → Fin m ⊕ (Fin x ⊕ Fin y)) = (m + x + y) ^ m := by
    simp [add_assoc]
  rw [← htotal, ← Finset.card_univ]
  have hdecomp :
      (Finset.univ : Finset (Fin m → Fin m ⊕ (Fin x ⊕ Fin y))).card =
        ∑ A : Finset (Fin m),
          (Finset.univ.filter (fun p : Fin m → Fin m ⊕ (Fin x ⊕ Fin y) => hitsLeft p = A)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := hitsLeft) (t := Finset.univ)]
    intro p _; exact Finset.mem_univ _
  rw [hdecomp]
  simp_rw [card_fiber_hitsLeft]
  rw [sum_finset_card_eq (fun j => abelTerm j x * (m - j + y) ^ (m - j))]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma abelTerm_one_eq (k : ℕ) (hk : 1 ≤ k) : abelTerm (k - 1) 1 = k ^ (k - 2) := by
  by_cases hk1 : k = 1
  · subst hk1; simp [abelTerm]
  · have hne : k - 1 ≠ 0 := by omega
    have hadd : 1 + (k - 1) = k := by omega
    have hsub : k - 1 - 1 = k - 2 := by omega
    simp [abelTerm, hne, hadd, hsub]

lemma abel_single_tree_sum (N d : ℕ) (hd : 1 ≤ d) (hdN : d < N) :
    let M := N - d
    ∑ k ∈ Finset.Icc 1 M, (M - 1).choose (k - 1) * k ^ (k - 2) * (N - k) ^ (M - k) =
      N ^ (M - 1) := by
  intro M
  have hM : 1 ≤ M := by omega
  have habel := abel_form_two (M - 1) 1 d
  have hbase : M - 1 + 1 + d = N := by omega
  rw [hbase] at habel
  rw [← habel]
  refine Finset.sum_nbij (fun k => k - 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]; omega
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
    dsimp only at heq
    omega
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_range] at hj
    exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), Nat.add_sub_cancel j 1⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have h1 : abelTerm (k - 1) 1 = k ^ (k - 2) := abelTerm_one_eq k hk.1
    have h2 : M - 1 - (k - 1) = M - k := by omega
    have h3 : M - 1 - (k - 1) + d = N - k := by omega
    rw [h1, h3, h2]

lemma abel_joint_pair_sum (N d : ℕ) (hd : 1 ≤ d) (hdN : d + 2 ≤ N) :
    let M := N - d
    ∑ k₁ ∈ Finset.Icc 1 (M - 1), ∑ k₂ ∈ Finset.Icc 1 (M - k₁),
      (M - 2).choose (k₁ - 1) * (M - 1 - k₁).choose (k₂ - 1) *
        k₁ ^ (k₁ - 2) * k₂ ^ (k₂ - 2) * (N - k₁ - k₂) ^ (M - k₁ - k₂) =
      N ^ (M - 2) := by
  intro M
  have hinner : ∀ k₁ ∈ Finset.Icc 1 (M - 1),
      ∑ k₂ ∈ Finset.Icc 1 (M - k₁),
        (M - 2).choose (k₁ - 1) * (M - 1 - k₁).choose (k₂ - 1) *
          k₁ ^ (k₁ - 2) * k₂ ^ (k₂ - 2) * (N - k₁ - k₂) ^ (M - k₁ - k₂) =
        (M - 2).choose (k₁ - 1) * k₁ ^ (k₁ - 2) * (N - k₁) ^ (M - 1 - k₁) := by
    intro k₁ hk₁
    rw [Finset.mem_Icc] at hk₁
    have hdN' : d < N - k₁ := by omega
    have hM' : N - k₁ - d = M - k₁ := by omega
    have hsum := abel_single_tree_sum (N - k₁) d hd hdN'
    dsimp only at hsum
    rw [hM'] at hsum
    have hsub1 : M - k₁ - 1 = M - 1 - k₁ := by omega
    rw [hsub1] at hsum
    calc ∑ k₂ ∈ Finset.Icc 1 (M - k₁),
            (M - 2).choose (k₁ - 1) * (M - 1 - k₁).choose (k₂ - 1) *
              k₁ ^ (k₁ - 2) * k₂ ^ (k₂ - 2) * (N - k₁ - k₂) ^ (M - k₁ - k₂)
        = ∑ k₂ ∈ Finset.Icc 1 (M - k₁),
            ((M - 2).choose (k₁ - 1) * k₁ ^ (k₁ - 2)) *
              ((M - 1 - k₁).choose (k₂ - 1) * k₂ ^ (k₂ - 2) * (N - k₁ - k₂) ^ (M - k₁ - k₂)) := by
          refine Finset.sum_congr rfl fun k₂ _ => ?_; ring
      _ = ((M - 2).choose (k₁ - 1) * k₁ ^ (k₁ - 2)) *
            ∑ k₂ ∈ Finset.Icc 1 (M - k₁),
              (M - 1 - k₁).choose (k₂ - 1) * k₂ ^ (k₂ - 2) * (N - k₁ - k₂) ^ (M - k₁ - k₂) := by
          rw [← Finset.mul_sum]
      _ = (M - 2).choose (k₁ - 1) * k₁ ^ (k₁ - 2) * (N - k₁) ^ (M - 1 - k₁) := by
          rw [hsum]
  rw [Finset.sum_congr rfl hinner]
  have houter := abel_single_tree_sum N (d + 1) (by omega) (by omega)
  dsimp only at houter
  have hM1 : N - (d + 1) = M - 1 := by omega
  have hM2 : M - 1 - 1 = M - 2 := by omega
  rw [hM1, hM2] at houter
  exact houter

end
end VowParallelCollision
