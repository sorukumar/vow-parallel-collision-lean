/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import VowParallelCollision.Defs
public import VowParallelCollision.M1.CayleyForest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Finite-`N` DP Ancestor-Tree Laws (Single & Golden Pair)

Proves the exact finite-`N` single ancestor-tree distribution `singleTreeProb N d k`
and the exact finite-`N` joint golden-pair distribution `jointTreeProb N d k₁ k₂` under
both `Fyy` (`nonDPAnc`, `y.val < d`) and `Fcol` (`branchAnc`) for Theorem 2 (`M1`).
-/

@[expose] public section

namespace VowParallelCollision

open scoped BigOperators Classical
noncomputable section

/-! ### Unified ancestor set `ancOn` and relation to `nonDPAnc` / `branchAnc` -/

def nonDPSet (N d : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun x : Fin N => d ≤ x.val)

lemma card_nonDPSet {N d : ℕ} (hdN : d ≤ N) : (nonDPSet N d).card = N - d := by
  let e : ↥(nonDPSet N d) ≃ Fin (N - d) :=
    { toFun := fun ⟨x, hx⟩ =>
        have hdx : d ≤ x.val := (Finset.mem_filter.mp hx).2
        ⟨x.val - d, by omega⟩
      invFun := fun j =>
        ⟨⟨d + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
      left_inv := fun ⟨x, hx⟩ => by
        have hdx : d ≤ x.val := (Finset.mem_filter.mp hx).2
        apply Subtype.ext; ext; dsimp; omega
      right_inv := fun j => by
        ext; dsimp; omega }
  have hcard := Fintype.card_congr e
  simpa only [Fintype.card_coe, Fintype.card_fin] using hcard

def ancOn {N : ℕ} (A : Finset (Fin N)) (f : Fin N → Fin N) (u : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun x => ∃ t : ℕ, (∀ i < t, f^[i] x ∈ A) ∧ f^[t] x = u)

lemma mem_ancOn_self {N : ℕ} (A : Finset (Fin N)) (f : Fin N → Fin N) (u : Fin N) :
    u ∈ ancOn A f u := by
  simp only [ancOn, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨0, fun _ hi => absurd hi (Nat.not_lt_zero _), rfl⟩

lemma ancOn_erase_subset {N : ℕ} (A : Finset (Fin N)) (f : Fin N → Fin N) (u : Fin N) :
    (ancOn A f u).erase u ⊆ A := by
  intro x hx
  have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
  obtain ⟨t, hA, htu⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
  cases t with
  | zero => exact absurd htu hxu
  | succ t' => exact hA 0 (Nat.succ_pos t')

lemma ancOn_disjoint {N : ℕ} {A : Finset (Fin N)} (f : Fin N → Fin N) {u v : Fin N}
    (huv : u ≠ v) (huA : u ∉ A) (hvA : v ∉ A) :
    Disjoint (ancOn A f u) (ancOn A f v) := by
  rw [Finset.disjoint_left]
  intro x hxu hxv
  obtain ⟨t₁, hA₁, ht₁⟩ := (Finset.mem_filter.mp hxu).2
  obtain ⟨t₂, hA₂, ht₂⟩ := (Finset.mem_filter.mp hxv).2
  rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
  · exact huA (ht₁ ▸ hA₂ t₁ hlt)
  · subst heq; exact huv (ht₁.symm.trans ht₂)
  · exact hvA (ht₂ ▸ hA₁ t₂ hgt)

lemma nonDPAnc_eq_ancOn {N : ℕ} (d : ℕ) (f : Fin N → Fin N) (u : Fin N) :
    nonDPAnc d f u = ancOn ((nonDPSet N d).erase u) f u := by
  ext x
  simp only [nonDPAnc, ancOn, nonDPSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_erase]
  constructor
  · intro hex
    let t := Nat.find hex
    obtain ⟨hA, htu⟩ := Nat.find_spec hex
    refine ⟨t, fun i hi => ⟨?_, hA i hi⟩, htu⟩
    intro hiu
    exact Nat.find_min hex hi ⟨fun j hj => hA j (lt_trans hj hi), hiu⟩
  · rintro ⟨t, hA, htu⟩
    exact ⟨t, fun i hi => (hA i hi).2, htu⟩

lemma branchAnc_eq_ancOn {N : ℕ} (d : ℕ) (f : Fin N → Fin N) (u v : Fin N) :
    branchAnc d f u v = ancOn (((nonDPSet N d).erase u).erase v) f u := by
  ext x
  simp only [branchAnc, ancOn, nonDPSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_erase]
  constructor <;> rintro ⟨t, hA, htu⟩
  · exact ⟨t, fun i hi => ⟨(hA i hi).2.2, (hA i hi).2.1, (hA i hi).1⟩, htu⟩
  · exact ⟨t, fun i hi => ⟨(hA i hi).2.2, (hA i hi).2.1, (hA i hi).1⟩, htu⟩

lemma nonDPAnc_eq_branchAnc_of_dp_image {N d : ℕ} {f : Fin N → Fin N} {u v y : Fin N}
    (hu : d ≤ u.val) (hy : y.val < d) (hfv : f v = y) :
    nonDPAnc d f u = branchAnc d f u v := by
  ext x
  simp only [nonDPAnc, branchAnc, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hex
    let t := Nat.find hex
    obtain ⟨hA, htu⟩ := Nat.find_spec hex
    refine ⟨t, fun i hi => ⟨hA i hi, ?_, ?_⟩, htu⟩
    · intro hiu
      exact Nat.find_min hex hi ⟨fun j hj => hA j (lt_trans hj hi), hiu⟩
    · intro hiv
      have hnext : f^[i + 1] x = y := by
        rw [Function.iterate_succ_apply', hiv, hfv]
      by_cases hit : i + 1 = t
      · rw [hit, htu] at hnext
        rw [hnext] at hu; omega
      · have hilt : i + 1 < t := by omega
        have hd := hA (i + 1) hilt
        rw [hnext] at hd; omega
  · rintro ⟨t, hA, htu⟩
    exact ⟨t, fun i hi => (hA i hi).1, htu⟩

/-! ### Restriction of `f : Fin N → Fin N` to `A : Finset (Fin N)` -/

def extMap {N : ℕ} {A : Finset (Fin N)} (g : ↥A → Fin N) (x : Fin N) : Fin N :=
  if hx : x ∈ A then g ⟨x, hx⟩ else x

def ancOnRestr {N : ℕ} (A : Finset (Fin N)) (g : ↥A → Fin N) (u : Fin N) : Finset (Fin N) :=
  ancOn A (extMap g) u

lemma mem_ancOnRestr_self {N : ℕ} (A : Finset (Fin N)) (g : ↥A → Fin N) (u : Fin N) :
    u ∈ ancOnRestr A g u :=
  mem_ancOn_self A (extMap g) u

lemma ancOnRestr_erase_subset {N : ℕ} (A : Finset (Fin N)) (g : ↥A → Fin N) (u : Fin N) :
    (ancOnRestr A g u).erase u ⊆ A :=
  ancOn_erase_subset A (extMap g) u

lemma extMap_iterate_eq_of_mem {N : ℕ} {A : Finset (Fin N)} (f : Fin N → Fin N)
    (g : ↥A → Fin N) (hfg : ∀ z : ↥A, g z = f z.1) {x : Fin N} {t : ℕ}
    (hA : ∀ i < t, f^[i] x ∈ A) :
    ∀ i ≤ t, (extMap g)^[i] x = f^[i] x := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    have hmem : f^[i] x ∈ A := hA i (by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hprev]
    simp only [extMap, hmem, dite_true, hfg]

lemma iterate_eq_extMap_of_mem {N : ℕ} {A : Finset (Fin N)} (f : Fin N → Fin N)
    (g : ↥A → Fin N) (hfg : ∀ z : ↥A, g z = f z.1) {x : Fin N} {t : ℕ}
    (hA : ∀ i < t, (extMap g)^[i] x ∈ A) :
    ∀ i ≤ t, f^[i] x = (extMap g)^[i] x := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    have hmem : (extMap g)^[i] x ∈ A := hA i (by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hprev]
    simp only [extMap, hmem, dite_true, hfg]

lemma ancOn_eq_ancOnRestr {N : ℕ} (A : Finset (Fin N)) (f : Fin N → Fin N) (u : Fin N) :
    ancOn A f u = ancOnRestr A (fun z : ↥A => f z.1) u := by
  ext x
  simp only [ancOnRestr, ancOn, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨t, hA, htu⟩
  · have hEq := extMap_iterate_eq_of_mem f (fun z : ↥A => f z.1) (fun _ => rfl) hA
    exact ⟨t, fun i hi => (hEq i (by omega)).symm ▸ hA i hi, (hEq t (le_refl t)).symm ▸ htu⟩
  · have hEq := iterate_eq_extMap_of_mem f (fun z : ↥A => f z.1) (fun _ => rfl) hA
    exact ⟨t, fun i hi => (hEq i (by omega)).symm ▸ hA i hi, (hEq t (le_refl t)).symm ▸ htu⟩

/-! ### Product-factorization lemma for independent coordinate conditioning -/

lemma condProb_indep_of_restr {N : ℕ} (A : Finset (Fin N))
    {P : (↥A → Fin N) → Prop} {Q : (↥Aᶜ → Fin N) → Prop}
    (hQ : ∃ h : ↥Aᶜ → Fin N, Q h)
    (FQ FP_all : Finset (Fin N → Fin N)) (FP_A : Finset (↥A → Fin N))
    (hFQ : ∀ f, f ∈ FQ ↔ Q (fun x : ↥Aᶜ => f x.1))
    (hFP_all : ∀ f, f ∈ FP_all ↔ f ∈ FQ ∧ P (fun x : ↥A => f x.1))
    (hFP_A : ∀ g, g ∈ FP_A ↔ P g) :
    (FP_all.card : ℝ) / (FQ.card : ℝ) = (FP_A.card : ℝ) / ((N : ℝ) ^ A.card) := by
  let split : (Fin N → Fin N) ≃ (↥A → Fin N) × (↥Aᶜ → Fin N) :=
    { toFun := fun f => (fun x => f x.1, fun x => f x.1)
      invFun := fun p x => if hx : x ∈ A then p.1 ⟨x, hx⟩ else p.2 ⟨x, Finset.mem_compl.mpr hx⟩
      left_inv := fun f => by ext x; by_cases hx : x ∈ A <;> simp [hx]
      right_inv := fun ⟨g, h⟩ => by
        apply Prod.ext
        · ext ⟨x, hx⟩; simp [hx]
        · ext ⟨x, hx⟩; simp [Finset.mem_compl.mp hx] }
  let FQ_Ac : Finset (↥Aᶜ → Fin N) := Finset.univ.filter Q
  have hQne_fin : FQ_Ac.Nonempty := by
    obtain ⟨h, hh⟩ := hQ
    exact ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ h, hh⟩⟩
  have hcard_FQ : FQ.card = N ^ A.card * FQ_Ac.card := by
    let eQ : ↥FQ ≃ (↥A → Fin N) × ↥FQ_Ac :=
      { toFun := fun ⟨f, hf⟩ =>
          ((split f).1, ⟨(split f).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hFQ f).mp hf⟩⟩)
        invFun := fun ⟨g, ⟨h, hh⟩⟩ =>
          ⟨split.symm (g, h), by
            have hQ' : Q h := (Finset.mem_filter.mp hh).2
            rw [hFQ]
            have hright : (fun x : ↥Aᶜ => (split.symm (g, h)) x.1) = h := by
              funext ⟨x, hx⟩; simp [split, Finset.mem_compl.mp hx]
            rw [hright]; exact hQ'⟩
        left_inv := fun ⟨f, _⟩ => by apply Subtype.ext; exact split.symm_apply_apply f
        right_inv := fun ⟨g, ⟨h, _⟩⟩ => by
          apply Prod.ext
          · funext ⟨x, hx⟩; simp [split]
          · apply Subtype.ext; funext ⟨x, hx⟩; simp [split, Finset.mem_compl.mp hx] }
    have hc := Fintype.card_congr eQ
    rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_coe, Fintype.card_fin] at hc
    exact hc
  have hcard_num : FP_all.card = FP_A.card * FQ_Ac.card := by
    let ePQ : ↥FP_all ≃ ↥FP_A × ↥FQ_Ac :=
      { toFun := fun ⟨f, hf⟩ =>
          have ⟨hfQ, hfP⟩ := (hFP_all f).mp hf
          (⟨(split f).1, (hFP_A _).mpr hfP⟩,
           ⟨(split f).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hFQ f).mp hfQ⟩⟩)
        invFun := fun ⟨⟨g, hg⟩, ⟨h, hh⟩⟩ =>
          ⟨split.symm (g, h), by
            have hP' : P g := (hFP_A g).mp hg
            have hQ' : Q h := (Finset.mem_filter.mp hh).2
            have hleft : (fun x : ↥A => (split.symm (g, h)) x.1) = g := by
              funext ⟨x, hx⟩; simp [split, hx]
            have hright : (fun x : ↥Aᶜ => (split.symm (g, h)) x.1) = h := by
              funext ⟨x, hx⟩; simp [split, Finset.mem_compl.mp hx]
            rw [hFP_all, hFQ, hright, hleft]
            exact ⟨hQ', hP'⟩⟩
        left_inv := fun ⟨f, _⟩ => by apply Subtype.ext; exact split.symm_apply_apply f
        right_inv := fun ⟨⟨g, _⟩, ⟨h, _⟩⟩ => by
          apply Prod.ext
          · apply Subtype.ext; funext ⟨x, hx⟩; simp [split]
          · apply Subtype.ext; funext ⟨x, hx⟩; simp [split, Finset.mem_compl.mp hx] }
    have hc := Fintype.card_congr ePQ
    rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe] at hc
    exact hc
  rw [hcard_num, hcard_FQ]
  have hQne : (FQ_Ac.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hQne_fin).ne'
  push_cast
  rw [mul_div_mul_right _ _ hQne]

/-! ### Forest-to-ancestor bridge helpers -/

private def treeVal {N : ℕ} {S' : Finset (Fin N)} (u : Fin N) : ↥S' ⊕ Unit → Fin N
  | Sum.inl x => x.1
  | Sum.inr () => u

private lemma treeVal_left_inv {N : ℕ} {S' : Finset (Fin N)} {u : Fin N} (huS' : u ∉ S')
    (z : ↥S' ⊕ Unit) :
    (if h : treeVal u z ∈ S' then Sum.inl ⟨treeVal u z, h⟩ else Sum.inr ()) = z := by
  cases z with
  | inl w => simp [treeVal, w.2]
  | inr r => cases r; simp [treeVal, huS']

private lemma mem_ancOnRestr_of_tree {N : ℕ} {A S' : Finset (Fin N)} (hS' : S' ⊆ A)
    (g : ↥A → Fin N) (u : Fin N) (p : ↥S' → ↥S' ⊕ Unit) (hp : isSumForest p)
    (hg : ∀ x : ↥S', g ⟨x.1, hS' x.2⟩ = treeVal u (p x)) :
    insert u S' ⊆ ancOnRestr A g u := by
  intro x hx
  rcases Finset.mem_insert.mp hx with hxu | hxS'
  · subst hxu; exact mem_ancOnRestr_self A g x
  · have hex := hp ⟨x, hxS'⟩
    let t := Nat.find hex
    have ht : ((sumStep p)^[t] (Sum.inl ⟨x, hxS'⟩)).isRight = true := Nat.find_spec hex
    have hsim : ∀ i ≤ t, (extMap g)^[i] x = treeVal u ((sumStep p)^[i] (Sum.inl ⟨x, hxS'⟩)) := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        have hnot : ¬ (((sumStep p)^[i] (Sum.inl ⟨x, hxS'⟩)).isRight = true) :=
          Nat.find_min hex (by omega)
        have hprev := ih (by omega)
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hprev]
        cases hstep : (sumStep p)^[i] (Sum.inl ⟨x, hxS'⟩) with
        | inr r => rw [hstep] at hnot; exact absurd rfl hnot
        | inl w =>
          have hwA : w.1 ∈ A := hS' w.2
          change extMap g w.1 = treeVal u (p w)
          simp [extMap, hwA, hg w]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, t, ?_, ?_⟩
    · intro i hi
      have hnot : ¬ (((sumStep p)^[i] (Sum.inl ⟨x, hxS'⟩)).isRight = true) :=
        Nat.find_min hex hi
      rw [hsim i (by omega)]
      cases hstep : (sumStep p)^[i] (Sum.inl ⟨x, hxS'⟩) with
      | inr r => rw [hstep] at hnot; exact absurd rfl hnot
      | inl w => exact hS' w.2
    · rw [hsim t (le_refl t)]
      cases hstep : (sumStep p)^[t] (Sum.inl ⟨x, hxS'⟩) with
      | inl w => rw [hstep] at ht; simp at ht
      | inr r => cases r; rfl

private lemma tree_of_ancOnRestr_eq {N : ℕ} {A S' : Finset (Fin N)} (hS' : S' ⊆ A)
    {g : ↥A → Fin N} {u : Fin N} (huA : u ∉ A) (heq : ancOnRestr A g u = insert u S') :
    (∀ x : ↥S', g ⟨x.1, hS' x.2⟩ ∈ insert u S') ∧
    isSumForest (fun x : ↥S' =>
      if h : g ⟨x.1, hS' x.2⟩ ∈ S' then Sum.inl ⟨g ⟨x.1, hS' x.2⟩, h⟩ else Sum.inr ()) := by
  have hclosed : ∀ x : ↥S', g ⟨x.1, hS' x.2⟩ ∈ insert u S' := by
    intro x
    have hxmem : x.1 ∈ ancOnRestr A g u := heq ▸ Finset.mem_insert_of_mem x.2
    obtain ⟨t, hA, htu⟩ := (Finset.mem_filter.mp hxmem).2
    cases t with
    | zero =>
      have : x.1 = u := htu
      exact absurd (this ▸ hS' x.2) huA
    | succ t' =>
      have hgx : g ⟨x.1, hS' x.2⟩ = extMap g x.1 := by simp [extMap, hS' x.2]
      rw [hgx, ← heq]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, t', ?_, ?_⟩
      · intro i hi
        have := hA (i + 1) (by omega)
        rwa [Function.iterate_succ_apply] at this
      · rwa [Function.iterate_succ_apply] at htu
  refine ⟨hclosed, ?_⟩
  let p : ↥S' → ↥S' ⊕ Unit := fun x =>
    if h : g ⟨x.1, hS' x.2⟩ ∈ S' then Sum.inl ⟨g ⟨x.1, hS' x.2⟩, h⟩ else Sum.inr ()
  intro ⟨x, hxS'⟩
  have hxmem : x ∈ ancOnRestr A g u := heq ▸ Finset.mem_insert_of_mem hxS'
  have hex : ∃ t : ℕ, (∀ i < t, (extMap g)^[i] x ∈ A) ∧ (extMap g)^[t] x = u :=
    (Finset.mem_filter.mp hxmem).2
  let t := Nat.find hex
  obtain ⟨hA, htu⟩ := Nat.find_spec hex
  have hmem_iter : ∀ i < t, (extMap g)^[i] x ∈ S' := by
    intro i hi
    have hanc : (extMap g)^[i] x ∈ ancOnRestr A g u := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, t - i, ?_, ?_⟩
      · intro j hj
        have hsum : j + i < t := by omega
        have := hA (j + i) hsum
        rwa [Function.iterate_add_apply] at this
      · have hsum : (t - i) + i = t := by omega
        rw [← Function.iterate_add_apply, hsum, htu]
    rw [heq] at hanc
    rcases Finset.mem_insert.mp hanc with hiu | hiS'
    · exact absurd (hiu ▸ hA i hi) huA
    · exact hiS'
  have hsim : ∀ i (hi : i < t),
      (sumStep p)^[i] (Sum.inl ⟨x, hxS'⟩) = Sum.inl ⟨(extMap g)^[i] x, hmem_iter i hi⟩ := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      rw [Function.iterate_succ_apply', hprev]
      have hiA : (extMap g)^[i] x ∈ A := hA i (by omega)
      have hnext_eq : g ⟨(extMap g)^[i] x, hiA⟩ = (extMap g)^[i + 1] x := by
        rw [Function.iterate_succ_apply']; simp [extMap, hiA]
      have hnextS : g ⟨(extMap g)^[i] x, hiA⟩ ∈ S' := by
        rw [hnext_eq]; exact hmem_iter (i + 1) hi
      simp only [sumStep, p, hnextS, dite_true, Sum.inl.injEq, Subtype.mk.injEq]
      exact hnext_eq
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    have htu' : (extMap g)^[t] x = u := htu
    rw [ht0] at htu'
    exact huA (htu' ▸ hS' hxS')
  refine ⟨t, ?_⟩
  have hprev := hsim (t - 1) (by omega)
  have ht_eq : t = (t - 1) + 1 := by omega
  rw [ht_eq, Function.iterate_succ_apply', hprev]
  have hiA : (extMap g)^[t - 1] x ∈ A := hA (t - 1) (by omega)
  have hnext_eq : g ⟨(extMap g)^[t - 1] x, hiA⟩ = u := by
    have : (extMap g)^[(t - 1) + 1] x = u := ht_eq ▸ htu
    rw [Function.iterate_succ_apply'] at this
    simpa [extMap, hiA] using this
  have hnotS : ¬ (g ⟨(extMap g)^[t - 1] x, hiA⟩ ∈ S') := by
    rw [hnext_eq]; exact fun h => huA (hS' h)
  simp only [sumStep, hnotS, dite_false]
  rfl

/-! ### Exact single-root count and Theorem 2, Conjunct 1 -/

private lemma card_restr_ancOn_eq_set {N : ℕ} {A S' : Finset (Fin N)} (hS' : S' ⊆ A)
    {u : Fin N} (huA : u ∉ A) :
    (Finset.univ.filter (fun g : ↥A → Fin N => ancOnRestr A g u = insert u S')).card =
      abelTerm S'.card 1 * (N - (S'.card + 1)) ^ (A.card - S'.card) := by
  let S : Finset (Fin N) := insert u S'
  let R : Finset (Fin N) := A \ S'
  let U : Finset (Fin N) := Finset.univ \ S
  have huS' : u ∉ S' := fun h => huA (hS' h)
  let fwd1 : ∀ (g : ↥A → Fin N), ancOnRestr A g u = S → (↥S' → ↥S' ⊕ Unit) :=
    fun g _ x => if h : g ⟨x.1, hS' x.2⟩ ∈ S' then Sum.inl ⟨g ⟨x.1, hS' x.2⟩, h⟩ else Sum.inr ()
  let fwd2 : ∀ (g : ↥A → Fin N), ancOnRestr A g u = S → (↥R → ↥U) :=
    fun g heq x =>
      have hxA : x.1 ∈ A := (Finset.mem_sdiff.mp x.2).1
      have hxnS' : x.1 ∉ S' := (Finset.mem_sdiff.mp x.2).2
      ⟨g ⟨x.1, hxA⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => by
        have hgx : extMap g x.1 ∈ ancOnRestr A g u := by
          rw [heq]; simpa [extMap, hxA] using hmem
        obtain ⟨t, hA, htu⟩ := (Finset.mem_filter.mp hgx).2
        have hxanc : x.1 ∈ ancOnRestr A g u := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, t + 1, ?_, ?_⟩
          · intro i hi
            cases i with
            | zero => exact hxA
            | succ i' =>
              have := hA i' (by omega)
              rwa [Function.iterate_succ_apply]
          · rwa [Function.iterate_succ_apply]
        rw [heq] at hxanc
        rcases Finset.mem_insert.mp hxanc with rfl | hxS'
        · exact huA hxA
        · exact hxnS' hxS'⟩⟩
  let bwd : (↥S' → ↥S' ⊕ Unit) → (↥R → ↥U) → (↥A → Fin N) :=
    fun p q x =>
      if hx : x.1 ∈ S' then treeVal u (p ⟨x.1, hx⟩)
      else (q ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).1
  have hbwd_eq : ∀ (p : ↥S' → ↥S' ⊕ Unit) (q : ↥R → ↥U),
      isSumForest p → ancOnRestr A (bwd p q) u = S := by
    intro p q hp
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨t, hA, htu⟩ := (Finset.mem_filter.mp hx).2
      clear hx
      induction t generalizing x with
      | zero =>
        have hxu : x = u := htu
        subst hxu; exact Finset.mem_insert_self x S'
      | succ t ih =>
        have hxA : x ∈ A := hA 0 (Nat.succ_pos t)
        have hnext : extMap (bwd p q) x ∈ S := ih
          (fun i hi => by
            have := hA (i + 1) (by omega)
            rwa [Function.iterate_succ_apply] at this)
          (by rwa [Function.iterate_succ_apply] at htu)
        by_cases hxS' : x ∈ S'
        · exact Finset.mem_insert_of_mem hxS'
        · exfalso
          have hval : extMap (bwd p q) x = (q ⟨x, Finset.mem_sdiff.mpr ⟨hxA, hxS'⟩⟩).1 := by
            simp [extMap, hxA, bwd, hxS']
          have hnotS : (q ⟨x, Finset.mem_sdiff.mpr ⟨hxA, hxS'⟩⟩).1 ∉ S :=
            (Finset.mem_sdiff.mp (q ⟨x, Finset.mem_sdiff.mpr ⟨hxA, hxS'⟩⟩).2).2
          exact hnotS (hval ▸ hnext)
    · exact mem_ancOnRestr_of_tree hS' (bwd p q) u p hp (fun x => by simp [bwd, x.2])
  let e : ↥(Finset.univ.filter (fun g : ↥A → Fin N => ancOnRestr A g u = S)) ≃
      ↥(Finset.univ.filter (isSumForest (V := ↥S') (R := Unit))) × (↥R → ↥U) :=
    { toFun := fun ⟨g, hg⟩ =>
        have heq : ancOnRestr A g u = S := (Finset.mem_filter.mp hg).2
        (⟨fwd1 g heq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (tree_of_ancOnRestr_eq hS' huA heq).2⟩⟩,
         fwd2 g heq)
      invFun := fun ⟨⟨p, hp⟩, q⟩ =>
        ⟨bwd p q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbwd_eq p q (Finset.mem_filter.mp hp).2⟩⟩
      left_inv := fun ⟨g, hg⟩ => by
        apply Subtype.ext; funext ⟨x, hxA⟩
        have heq : ancOnRestr A g u = S := (Finset.mem_filter.mp hg).2
        have hclosed := (tree_of_ancOnRestr_eq hS' huA heq).1
        by_cases hxS' : x ∈ S'
        · simp only [bwd, hxS', dite_true, fwd1]
          split_ifs with hmem
          · rfl
          · have h1 := hclosed ⟨x, hxS'⟩
            rcases Finset.mem_insert.mp h1 with hgu | hgS'
            · exact hgu.symm
            · exact absurd hgS' hmem
        · simp [bwd, hxS', fwd2]
      right_inv := fun ⟨⟨p, hp⟩, q⟩ => by
        apply Prod.ext
        · apply Subtype.ext; funext ⟨x, hxS'⟩
          have hb : bwd p q ⟨x, hS' hxS'⟩ = treeVal u (p ⟨x, hxS'⟩) := by simp [bwd, hxS']
          dsimp only [fwd1]
          simp only [hb]
          exact treeVal_left_inv huS' (p ⟨x, hxS'⟩)
        · funext ⟨x, hxR⟩
          have hxnS' : x ∉ S' := (Finset.mem_sdiff.mp hxR).2
          apply Subtype.ext
          simp [fwd2, bwd, hxnS'] }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
    Fintype.card_coe, Fintype.card_coe] at hcard
  rw [hcard]
  have hforest : (Finset.univ.filter (isSumForest (V := ↥S') (R := Unit))).card = abelTerm S'.card 1 :=
    (card_isSumForest_eq_of_card_eq (V₂ := Fin S'.card) (R₂ := Fin 1) (by simp) (by simp)).trans
      (card_isSumForest_eq_abelTerm S'.card 1)
  have hScard : S.card = S'.card + 1 := Finset.card_insert_of_notMem huS'
  have hUcard : U.card = N - (S'.card + 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hScard]
  have hRcard : R.card = A.card - S'.card := Finset.card_sdiff_of_subset hS'
  rw [hforest, hUcard, hRcard]

lemma unifProb_nonDPAnc_card {N d : ℕ} (_hd : 1 ≤ d) (hdN : d < N)
    (u : Fin N) (hu : d ≤ u.val) (k : ℕ) (hk1 : 1 ≤ k) (hkM : k ≤ N - d) :
    unifProb (fun f : Fin N → Fin N => (nonDPAnc d f u).card = k) = singleTreeProb N d k := by
  let M := N - d
  let A : Finset (Fin N) := (nonDPSet N d).erase u
  have hu_nonDP : u ∈ nonDPSet N d := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
  have huA : u ∉ A := Finset.notMem_erase u (nonDPSet N d)
  have hAcard : A.card = M - 1 := by
    rw [Finset.card_erase_of_mem hu_nonDP, card_nonDPSet (by omega)]
  have hprob : unifProb (fun f : Fin N → Fin N => (nonDPAnc d f u).card = k) =
      ((Finset.univ.filter (fun g : ↥A → Fin N => (ancOnRestr A g u).card = k)).card : ℝ) /
        ((N : ℝ) ^ A.card) := by
    unfold unifProb
    rw [← Finset.card_univ]
    refine condProb_indep_of_restr A
      (P := fun g => (ancOnRestr A g u).card = k)
      (Q := fun _ => True)
      ⟨fun _ => ⟨0, by omega⟩, trivial⟩
      Finset.univ _ _
      (fun _ => by simp)
      (fun f => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [nonDPAnc_eq_ancOn d f u, ancOn_eq_ancOnRestr A f u])
      (fun g => by simp)
  rw [hprob]
  have hcard_num : (Finset.univ.filter (fun g : ↥A → Fin N => (ancOnRestr A g u).card = k)).card =
      (M - 1).choose (k - 1) * k ^ (k - 2) * (N - k) ^ (M - k) := by
    let eraseOf : (↥A → Fin N) → Finset (Fin N) := fun g => (ancOnRestr A g u).erase u
    have hmaps : ∀ g ∈ Finset.univ.filter (fun g : ↥A → Fin N => (ancOnRestr A g u).card = k),
        eraseOf g ∈ A.powersetCard (k - 1) := by
      intro g hg
      have hgk : (ancOnRestr A g u).card = k := (Finset.mem_filter.mp hg).2
      refine Finset.mem_powersetCard.mpr ⟨ancOnRestr_erase_subset A g u, ?_⟩
      dsimp only [eraseOf]
      rw [Finset.card_erase_of_mem (mem_ancOnRestr_self A g u), hgk]
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ S' ∈ A.powersetCard (k - 1),
        ((Finset.univ.filter (fun g : ↥A → Fin N => (ancOnRestr A g u).card = k)).filter
          (fun g => eraseOf g = S')).card = k ^ (k - 2) * (N - k) ^ (M - k) := by
      intro S' hS'
      obtain ⟨hsub, hS'card⟩ := Finset.mem_powersetCard.mp hS'
      have huS' : u ∉ S' := fun h => huA (hsub h)
      have hfilt : (Finset.univ.filter (fun g : ↥A → Fin N => (ancOnRestr A g u).card = k)).filter
          (fun g => eraseOf g = S') =
          Finset.univ.filter (fun g : ↥A → Fin N => ancOnRestr A g u = insert u S') := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, eraseOf]
        constructor
        · rintro ⟨_, herase⟩
          rw [← herase, Finset.insert_erase (mem_ancOnRestr_self A g u)]
        · intro heq
          refine ⟨?_, ?_⟩
          · rw [heq, Finset.card_insert_of_notMem huS', hS'card]; omega
          · rw [heq, Finset.erase_insert huS']
      rw [hfilt, card_restr_ancOn_eq_set hsub huA, hS'card, hAcard]
      have h1 : abelTerm (k - 1) 1 = k ^ (k - 2) := abelTerm_one_eq k hk1
      have h2 : k - 1 + 1 = k := by omega
      have h3 : M - 1 - (k - 1) = M - k := by omega
      rw [h1, h2, h3]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard, hAcard,
      smul_eq_mul, mul_assoc]
  rw [hcard_num, hAcard]
  rfl

/-! ### Exact two-root count and Theorem 2, Conjuncts 2–3 -/

private lemma card_restr_ancOn_pair_eq_sets {N : ℕ} {A S₁' S₂' : Finset (Fin N)}
    (hS₁' : S₁' ⊆ A) (hS₂' : S₂' ⊆ A) (hdisj' : Disjoint S₁' S₂')
    {u v : Fin N} (huv : u ≠ v) (huA : u ∉ A) (hvA : v ∉ A) :
    (Finset.univ.filter (fun g : ↥A → Fin N =>
      ancOnRestr A g u = insert u S₁' ∧ ancOnRestr A g v = insert v S₂')).card =
      abelTerm S₁'.card 1 * abelTerm S₂'.card 1 *
        (N - (S₁'.card + 1) - (S₂'.card + 1)) ^ (A.card - S₁'.card - S₂'.card) := by
  let S₁ : Finset (Fin N) := insert u S₁'
  let S₂ : Finset (Fin N) := insert v S₂'
  let R : Finset (Fin N) := A \ (S₁' ∪ S₂')
  let U : Finset (Fin N) := Finset.univ \ (S₁ ∪ S₂)
  have huS₁' : u ∉ S₁' := fun h => huA (hS₁' h)
  have hvS₂' : v ∉ S₂' := fun h => hvA (hS₂' h)
  have huS₂' : u ∉ S₂' := fun h => huA (hS₂' h)
  have hvS₁' : v ∉ S₁' := fun h => hvA (hS₁' h)
  have hdisjS : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_insert.mp hx1 with rfl | hx1'
    · rcases Finset.mem_insert.mp hx2 with h | hx2'
      · exact huv h
      · exact huS₂' hx2'
    · rcases Finset.mem_insert.mp hx2 with rfl | hx2'
      · exact hvS₁' hx1'
      · exact Finset.disjoint_left.mp hdisj' hx1' hx2'
  let fwd1 : ∀ (g : ↥A → Fin N), ancOnRestr A g u = S₁ ∧ ancOnRestr A g v = S₂ → (↥S₁' → ↥S₁' ⊕ Unit) :=
    fun g _ x => if h : g ⟨x.1, hS₁' x.2⟩ ∈ S₁' then Sum.inl ⟨g ⟨x.1, hS₁' x.2⟩, h⟩ else Sum.inr ()
  let fwd2 : ∀ (g : ↥A → Fin N), ancOnRestr A g u = S₁ ∧ ancOnRestr A g v = S₂ → (↥S₂' → ↥S₂' ⊕ Unit) :=
    fun g _ x => if h : g ⟨x.1, hS₂' x.2⟩ ∈ S₂' then Sum.inl ⟨g ⟨x.1, hS₂' x.2⟩, h⟩ else Sum.inr ()
  let fwd3 : ∀ (g : ↥A → Fin N), ancOnRestr A g u = S₁ ∧ ancOnRestr A g v = S₂ → (↥R → ↥U) :=
    fun g heq x =>
      have hxA : x.1 ∈ A := (Finset.mem_sdiff.mp x.2).1
      have hxnU : x.1 ∉ S₁' ∪ S₂' := (Finset.mem_sdiff.mp x.2).2
      ⟨g ⟨x.1, hxA⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => by
        rcases Finset.mem_union.mp hmem with hmem1 | hmem2
        · have hgx : extMap g x.1 ∈ ancOnRestr A g u := by
            rw [heq.1]; simpa [extMap, hxA] using hmem1
          obtain ⟨t, hA, htu⟩ := (Finset.mem_filter.mp hgx).2
          have hxanc : x.1 ∈ ancOnRestr A g u := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, t + 1, ?_, ?_⟩
            · intro i hi
              cases i with
              | zero => exact hxA
              | succ i' =>
                have := hA i' (by omega)
                rwa [Function.iterate_succ_apply]
            · rwa [Function.iterate_succ_apply]
          rw [heq.1] at hxanc
          rcases Finset.mem_insert.mp hxanc with rfl | hxS₁'
          · exact huA hxA
          · exact hxnU (Finset.mem_union_left S₂' hxS₁')
        · have hgx : extMap g x.1 ∈ ancOnRestr A g v := by
            rw [heq.2]; simpa [extMap, hxA] using hmem2
          obtain ⟨t, hA, htv⟩ := (Finset.mem_filter.mp hgx).2
          have hxanc : x.1 ∈ ancOnRestr A g v := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, t + 1, ?_, ?_⟩
            · intro i hi
              cases i with
              | zero => exact hxA
              | succ i' =>
                have := hA i' (by omega)
                rwa [Function.iterate_succ_apply]
            · rwa [Function.iterate_succ_apply]
          rw [heq.2] at hxanc
          rcases Finset.mem_insert.mp hxanc with rfl | hxS₂'
          · exact hvA hxA
          · exact hxnU (Finset.mem_union_right S₁' hxS₂')⟩⟩
  let bwd : (↥S₁' → ↥S₁' ⊕ Unit) → (↥S₂' → ↥S₂' ⊕ Unit) → (↥R → ↥U) → (↥A → Fin N) :=
    fun p₁ p₂ q x =>
      if hx1 : x.1 ∈ S₁' then treeVal u (p₁ ⟨x.1, hx1⟩)
      else if hx2 : x.1 ∈ S₂' then treeVal v (p₂ ⟨x.1, hx2⟩)
      else (q ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, by
        intro h; rcases Finset.mem_union.mp h with h1 | h2
        · exact hx1 h1
        · exact hx2 h2⟩⟩).1
  have hbwd_eq : ∀ p₁ p₂ q, isSumForest p₁ → isSumForest p₂ →
      ancOnRestr A (bwd p₁ p₂ q) u = S₁ ∧ ancOnRestr A (bwd p₁ p₂ q) v = S₂ := by
    intro p₁ p₂ q hp₁ hp₂
    constructor
    · apply Finset.Subset.antisymm
      · intro x hx
        obtain ⟨t, hA, htu⟩ := (Finset.mem_filter.mp hx).2
        clear hx
        induction t generalizing x with
        | zero =>
          have hxu : x = u := htu
          subst hxu; exact Finset.mem_insert_self x S₁'
        | succ t ih =>
          have hxA : x ∈ A := hA 0 (Nat.succ_pos t)
          have hnext : extMap (bwd p₁ p₂ q) x ∈ S₁ := ih
            (fun i hi => by
              have := hA (i + 1) (by omega)
              rwa [Function.iterate_succ_apply] at this)
            (by rwa [Function.iterate_succ_apply] at htu)
          by_cases hx1 : x ∈ S₁'
          · exact Finset.mem_insert_of_mem hx1
          · exfalso
            by_cases hx2 : x ∈ S₂'
            · have hval : extMap (bwd p₁ p₂ q) x = treeVal v (p₂ ⟨x, hx2⟩) := by
                simp [extMap, hxA, bwd, hx1, hx2]
              have hinS₂ : extMap (bwd p₁ p₂ q) x ∈ S₂ := by
                rw [hval]
                cases p₂ ⟨x, hx2⟩ with
                | inl w => exact Finset.mem_insert_of_mem w.2
                | inr r => cases r; exact Finset.mem_insert_self v S₂'
              exact Finset.disjoint_left.mp hdisjS hnext hinS₂
            · have hxnU : x ∉ S₁' ∪ S₂' := by
                intro h; rcases Finset.mem_union.mp h with h1 | h2
                · exact hx1 h1
                · exact hx2 h2
              have hval : extMap (bwd p₁ p₂ q) x = (q ⟨x, Finset.mem_sdiff.mpr ⟨hxA, hxnU⟩⟩).1 := by
                simp [extMap, hxA, bwd, hx1, hx2]
              have hnotU : (q ⟨x, Finset.mem_sdiff.mpr ⟨hxA, hxnU⟩⟩).1 ∉ S₁ ∪ S₂ :=
                (Finset.mem_sdiff.mp (q ⟨x, Finset.mem_sdiff.mpr ⟨hxA, hxnU⟩⟩).2).2
              exact hnotU (Finset.mem_union_left S₂ (hval ▸ hnext))
      · exact mem_ancOnRestr_of_tree hS₁' (bwd p₁ p₂ q) u p₁ hp₁ (fun x => by simp [bwd, x.2])
    · apply Finset.Subset.antisymm
      · intro x hx
        obtain ⟨t, hA, htv⟩ := (Finset.mem_filter.mp hx).2
        clear hx
        induction t generalizing x with
        | zero =>
          have hxv : x = v := htv
          subst hxv; exact Finset.mem_insert_self x S₂'
        | succ t ih =>
          have hxA : x ∈ A := hA 0 (Nat.succ_pos t)
          have hnext : extMap (bwd p₁ p₂ q) x ∈ S₂ := ih
            (fun i hi => by
              have := hA (i + 1) (by omega)
              rwa [Function.iterate_succ_apply] at this)
            (by rwa [Function.iterate_succ_apply] at htv)
          by_cases hx2 : x ∈ S₂'
          · exact Finset.mem_insert_of_mem hx2
          · exfalso
            by_cases hx1 : x ∈ S₁'
            · have hval : extMap (bwd p₁ p₂ q) x = treeVal u (p₁ ⟨x, hx1⟩) := by
                simp [extMap, hxA, bwd, hx1]
              have hinS₁ : extMap (bwd p₁ p₂ q) x ∈ S₁ := by
                rw [hval]
                cases p₁ ⟨x, hx1⟩ with
                | inl w => exact Finset.mem_insert_of_mem w.2
                | inr r => cases r; exact Finset.mem_insert_self u S₁'
              exact Finset.disjoint_left.mp hdisjS hinS₁ hnext
            · have hxnU : x ∉ S₁' ∪ S₂' := by
                intro h; rcases Finset.mem_union.mp h with h1 | h2
                · exact hx1 h1
                · exact hx2 h2
              have hval : extMap (bwd p₁ p₂ q) x = (q ⟨x, Finset.mem_sdiff.mpr ⟨hxA, hxnU⟩⟩).1 := by
                simp [extMap, hxA, bwd, hx1, hx2]
              have hnotU : (q ⟨x, Finset.mem_sdiff.mpr ⟨hxA, hxnU⟩⟩).1 ∉ S₁ ∪ S₂ :=
                (Finset.mem_sdiff.mp (q ⟨x, Finset.mem_sdiff.mpr ⟨hxA, hxnU⟩⟩).2).2
              exact hnotU (Finset.mem_union_right S₁ (hval ▸ hnext))
      · refine mem_ancOnRestr_of_tree hS₂' (bwd p₁ p₂ q) v p₂ hp₂ (fun x => ?_)
        have hxn1 : x.1 ∉ S₁' := fun h => Finset.disjoint_left.mp hdisj' h x.2
        simp [bwd, hxn1, x.2]
  let e : ↥(Finset.univ.filter (fun g : ↥A → Fin N =>
      ancOnRestr A g u = S₁ ∧ ancOnRestr A g v = S₂)) ≃
      (↥(Finset.univ.filter (isSumForest (V := ↥S₁') (R := Unit))) ×
       ↥(Finset.univ.filter (isSumForest (V := ↥S₂') (R := Unit)))) × (↥R → ↥U) :=
    { toFun := fun ⟨g, hg⟩ =>
        have heq := (Finset.mem_filter.mp hg).2
        ((⟨fwd1 g heq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (tree_of_ancOnRestr_eq hS₁' huA heq.1).2⟩⟩,
          ⟨fwd2 g heq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (tree_of_ancOnRestr_eq hS₂' hvA heq.2).2⟩⟩),
         fwd3 g heq)
      invFun := fun ⟨⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩, q⟩ =>
        ⟨bwd p₁ p₂ q, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hbwd_eq p₁ p₂ q (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2⟩⟩
      left_inv := fun ⟨g, hg⟩ => by
        apply Subtype.ext; funext ⟨x, hxA⟩
        have heq := (Finset.mem_filter.mp hg).2
        have hc1 := (tree_of_ancOnRestr_eq hS₁' huA heq.1).1
        have hc2 := (tree_of_ancOnRestr_eq hS₂' hvA heq.2).1
        by_cases hx1 : x ∈ S₁'
        · simp only [bwd, hx1, dite_true, fwd1]
          split_ifs with hmem
          · rfl
          · rcases Finset.mem_insert.mp (hc1 ⟨x, hx1⟩) with hgu | hgS
            · exact hgu.symm
            · exact absurd hgS hmem
        · by_cases hx2 : x ∈ S₂'
          · simp only [bwd, hx1, hx2, dite_false, dite_true, fwd2]
            split_ifs with hmem
            · rfl
            · rcases Finset.mem_insert.mp (hc2 ⟨x, hx2⟩) with hgv | hgS
              · exact hgv.symm
              · exact absurd hgS hmem
          · simp [bwd, hx1, hx2, fwd3]
      right_inv := fun ⟨⟨⟨p₁, _⟩, ⟨p₂, _⟩⟩, q⟩ => by
        apply Prod.ext
        · apply Prod.ext
          · apply Subtype.ext; funext ⟨x, hx1⟩
            have hb : bwd p₁ p₂ q ⟨x, hS₁' hx1⟩ = treeVal u (p₁ ⟨x, hx1⟩) := by simp [bwd, hx1]
            dsimp only [fwd1]
            simp only [hb]
            exact treeVal_left_inv huS₁' (p₁ ⟨x, hx1⟩)
          · apply Subtype.ext; funext ⟨x, hx2⟩
            have hxn1 : x ∉ S₁' := fun h => Finset.disjoint_left.mp hdisj' h hx2
            have hb : bwd p₁ p₂ q ⟨x, hS₂' hx2⟩ = treeVal v (p₂ ⟨x, hx2⟩) := by
              simp [bwd, hxn1, hx2]
            dsimp only [fwd2]
            simp only [hb]
            exact treeVal_left_inv hvS₂' (p₂ ⟨x, hx2⟩)
        · funext ⟨x, hxR⟩
          have hxnU : x ∉ S₁' ∪ S₂' := (Finset.mem_sdiff.mp hxR).2
          have hxn1 : x ∉ S₁' := fun h => hxnU (Finset.mem_union_left S₂' h)
          have hxn2 : x ∉ S₂' := fun h => hxnU (Finset.mem_union_right S₁' h)
          apply Subtype.ext
          simp [fwd3, bwd, hxn1, hxn2] }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_fun, Fintype.card_coe, Fintype.card_coe] at hcard
  rw [hcard]
  have hf1 : (Finset.univ.filter (isSumForest (V := ↥S₁') (R := Unit))).card = abelTerm S₁'.card 1 :=
    (card_isSumForest_eq_of_card_eq (V₂ := Fin S₁'.card) (R₂ := Fin 1) (by simp) (by simp)).trans
      (card_isSumForest_eq_abelTerm S₁'.card 1)
  have hf2 : (Finset.univ.filter (isSumForest (V := ↥S₂') (R := Unit))).card = abelTerm S₂'.card 1 :=
    (card_isSumForest_eq_of_card_eq (V₂ := Fin S₂'.card) (R₂ := Fin 1) (by simp) (by simp)).trans
      (card_isSumForest_eq_abelTerm S₂'.card 1)
  have hS12 : (S₁ ∪ S₂).card = (S₁'.card + 1) + (S₂'.card + 1) := by
    rw [Finset.card_union_of_disjoint hdisjS, Finset.card_insert_of_notMem huS₁',
      Finset.card_insert_of_notMem hvS₂']
  have hUcard : U.card = N - (S₁'.card + 1) - (S₂'.card + 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hS12, Nat.sub_add_eq]
  have hRcard : R.card = A.card - S₁'.card - S₂'.card := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset hS₁' hS₂'),
      Finset.card_union_of_disjoint hdisj', Nat.sub_add_eq]
  rw [hf1, hf2, hUcard, hRcard]

private lemma card_restr_ancOn_pair_card_eq {N d : ℕ} (hdN : d + 2 ≤ N)
    {u v : Fin N} (huv : u ≠ v) (hu : d ≤ u.val) (hv : d ≤ v.val)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk12 : k₁ + k₂ ≤ N - d) :
    let M := N - d
    let A := ((nonDPSet N d).erase u).erase v
    (Finset.univ.filter (fun g : ↥A → Fin N =>
      (ancOnRestr A g u).card = k₁ ∧ (ancOnRestr A g v).card = k₂)).card =
      (M - 2).choose (k₁ - 1) * (M - 1 - k₁).choose (k₂ - 1) *
        k₁ ^ (k₁ - 2) * k₂ ^ (k₂ - 2) * (N - k₁ - k₂) ^ (M - k₁ - k₂) := by
  intro M A
  have hu_nonDP : u ∈ nonDPSet N d := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
  have hv_nonDP : v ∈ nonDPSet N d := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
  have hv_erase : v ∈ (nonDPSet N d).erase u := Finset.mem_erase.mpr ⟨huv.symm, hv_nonDP⟩
  have huA : u ∉ A := fun h => Finset.notMem_erase u (nonDPSet N d) (Finset.mem_of_mem_erase h)
  have hvA : v ∉ A := Finset.notMem_erase v ((nonDPSet N d).erase u)
  have hAcard : A.card = M - 2 := by
    rw [Finset.card_erase_of_mem hv_erase, Finset.card_erase_of_mem hu_nonDP,
      card_nonDPSet (by omega)]
    omega
  let pairOf : (↥A → Fin N) → Σ _ : Finset (Fin N), Finset (Fin N) :=
    fun g => ⟨(ancOnRestr A g u).erase u, (ancOnRestr A g v).erase v⟩
  let P : Finset (Σ _ : Finset (Fin N), Finset (Fin N)) :=
    (A.powersetCard (k₁ - 1)).sigma (fun S₁' => (A \ S₁').powersetCard (k₂ - 1))
  have hmaps : ∀ g ∈ Finset.univ.filter (fun g : ↥A → Fin N =>
      (ancOnRestr A g u).card = k₁ ∧ (ancOnRestr A g v).card = k₂), pairOf g ∈ P := by
    intro g hg
    obtain ⟨hg1, hg2⟩ := (Finset.mem_filter.mp hg).2
    refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
    · refine Finset.mem_powersetCard.mpr ⟨ancOnRestr_erase_subset A g u, ?_⟩
      dsimp only [pairOf]
      rw [Finset.card_erase_of_mem (mem_ancOnRestr_self A g u), hg1]
    · have hdisj : Disjoint (ancOnRestr A g u) (ancOnRestr A g v) :=
        ancOn_disjoint (extMap g) huv huA hvA
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        refine Finset.mem_sdiff.mpr ⟨ancOnRestr_erase_subset A g v hx, fun hx1 => ?_⟩
        exact Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase hx1) (Finset.mem_of_mem_erase hx)
      · dsimp only [pairOf]
        rw [Finset.card_erase_of_mem (mem_ancOnRestr_self A g v), hg2]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ p ∈ P,
      ((Finset.univ.filter (fun g : ↥A → Fin N =>
        (ancOnRestr A g u).card = k₁ ∧ (ancOnRestr A g v).card = k₂)).filter
        (fun g => pairOf g = p)).card =
        k₁ ^ (k₁ - 2) * k₂ ^ (k₂ - 2) * (N - k₁ - k₂) ^ (M - k₁ - k₂) := by
    rintro ⟨S₁', S₂'⟩ hp
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hS₁'sub, hS₁'card⟩ := Finset.mem_powersetCard.mp h1
    obtain ⟨hS₂'sub, hS₂'card⟩ := Finset.mem_powersetCard.mp h2
    have hS₂'A : S₂' ⊆ A := hS₂'sub.trans Finset.sdiff_subset
    have hdisj' : Disjoint S₁' S₂' := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (hS₂'sub hx2)).2 hx1
    have huS₁' : u ∉ S₁' := fun h => huA (hS₁'sub h)
    have hvS₂' : v ∉ S₂' := fun h => hvA (hS₂'A h)
    have hfilt : (Finset.univ.filter (fun g : ↥A → Fin N =>
        (ancOnRestr A g u).card = k₁ ∧ (ancOnRestr A g v).card = k₂)).filter
        (fun g => pairOf g = ⟨S₁', S₂'⟩) =
        Finset.univ.filter (fun g : ↥A → Fin N =>
          ancOnRestr A g u = insert u S₁' ∧ ancOnRestr A g v = insert v S₂') := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, pairOf, Sigma.mk.inj_iff,
        heq_eq_eq]
      constructor
      · rintro ⟨_, he1, he2⟩
        exact ⟨by rw [← he1, Finset.insert_erase (mem_ancOnRestr_self A g u)],
               by rw [← he2, Finset.insert_erase (mem_ancOnRestr_self A g v)]⟩
      · rintro ⟨he1, he2⟩
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · rw [he1, Finset.card_insert_of_notMem huS₁', hS₁'card]; omega
        · rw [he2, Finset.card_insert_of_notMem hvS₂', hS₂'card]; omega
        · rw [he1, Finset.erase_insert huS₁']
        · rw [he2, Finset.erase_insert hvS₂']
    rw [hfilt, card_restr_ancOn_pair_eq_sets hS₁'sub hS₂'A hdisj' huv huA hvA,
      hS₁'card, hS₂'card, hAcard]
    have ha1 : abelTerm (k₁ - 1) 1 = k₁ ^ (k₁ - 2) := abelTerm_one_eq k₁ hk₁
    have ha2 : abelTerm (k₂ - 1) 1 = k₂ ^ (k₂ - 2) := abelTerm_one_eq k₂ hk₂
    have hb1 : k₁ - 1 + 1 = k₁ := by omega
    have hb2 : k₂ - 1 + 1 = k₂ := by omega
    have hexp : M - 2 - (k₁ - 1) - (k₂ - 1) = M - k₁ - k₂ := by omega
    rw [ha1, ha2, hb1, hb2, hexp]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hPcard : P.card = (M - 2).choose (k₁ - 1) * (M - 1 - k₁).choose (k₂ - 1) := by
    rw [Finset.card_sigma]
    have hinner : ∀ S₁' ∈ A.powersetCard (k₁ - 1),
        ((A \ S₁').powersetCard (k₂ - 1)).card = (M - 1 - k₁).choose (k₂ - 1) := by
      intro S₁' hS₁'
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS₁'
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hsub, hAcard, hcard]
      have : M - 2 - (k₁ - 1) = M - 1 - k₁ := by omega
      rw [this]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard, hAcard,
      smul_eq_mul]
  rw [hPcard]
  ring

lemma condProb_branchAnc_pair_Fcol {N d : ℕ} (_hd : 1 ≤ d) (hdN : d + 2 ≤ N)
    (u v : Fin N) (huv : u ≠ v) (hu : d ≤ u.val) (hv : d ≤ v.val)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk12 : k₁ + k₂ ≤ N - d) :
    let Fcol := Finset.univ.filter (fun f : Fin N → Fin N => f u = f v)
    ((Fcol.filter (fun f => (branchAnc d f u v).card = k₁ ∧ (branchAnc d f v u).card = k₂)).card : ℝ) /
      (Fcol.card : ℝ) = jointTreeProb N d k₁ k₂ := by
  intro Fcol
  let M := N - d
  let A : Finset (Fin N) := ((nonDPSet N d).erase u).erase v
  have hu_nonDP : u ∈ nonDPSet N d := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
  have hv_nonDP : v ∈ nonDPSet N d := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
  have hv_erase : v ∈ (nonDPSet N d).erase u := Finset.mem_erase.mpr ⟨huv.symm, hv_nonDP⟩
  have huAc : u ∈ Aᶜ := Finset.mem_compl.mpr
    (fun h => Finset.notMem_erase u (nonDPSet N d) (Finset.mem_of_mem_erase h))
  have hvAc : v ∈ Aᶜ := Finset.mem_compl.mpr (Finset.notMem_erase v ((nonDPSet N d).erase u))
  have hAcard : A.card = M - 2 := by
    rw [Finset.card_erase_of_mem hv_erase, Finset.card_erase_of_mem hu_nonDP,
      card_nonDPSet (by omega)]
    omega
  have hcond := condProb_indep_of_restr A
    (P := fun g => (ancOnRestr A g u).card = k₁ ∧ (ancOnRestr A g v).card = k₂)
    (Q := fun h => h ⟨u, huAc⟩ = h ⟨v, hvAc⟩)
    ⟨fun _ => u, rfl⟩
    Fcol
    (Fcol.filter (fun f => (branchAnc d f u v).card = k₁ ∧ (branchAnc d f v u).card = k₂))
    (Finset.univ.filter (fun g : ↥A → Fin N =>
      (ancOnRestr A g u).card = k₁ ∧ (ancOnRestr A g v).card = k₂))
    (fun f => by simp [Fcol])
    (fun f => by
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      have h1 : branchAnc d f u v = ancOnRestr A (fun x : ↥A => f x.1) u := by
        rw [branchAnc_eq_ancOn, ancOn_eq_ancOnRestr]
      have h2 : branchAnc d f v u = ancOnRestr A (fun x : ↥A => f x.1) v := by
        rw [branchAnc_eq_ancOn, Finset.erase_right_comm, ancOn_eq_ancOnRestr]
      rw [h1, h2])
    (fun g => by simp)
  rw [hcond, card_restr_ancOn_pair_card_eq hdN huv hu hv hk₁ hk₂ hk12, hAcard]
  rfl

lemma condProb_nonDPAnc_pair_Fyy {N d : ℕ} (_hd : 1 ≤ d) (hdN : d + 2 ≤ N)
    (u v y : Fin N) (huv : u ≠ v) (hu : d ≤ u.val) (hv : d ≤ v.val) (hy : y.val < d)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk12 : k₁ + k₂ ≤ N - d) :
    let Fyy := Finset.univ.filter (fun f : Fin N → Fin N => f u = y ∧ f v = y)
    ((Fyy.filter (fun f => (nonDPAnc d f u).card = k₁ ∧ (nonDPAnc d f v).card = k₂)).card : ℝ) /
      (Fyy.card : ℝ) = jointTreeProb N d k₁ k₂ := by
  intro Fyy
  let M := N - d
  let A : Finset (Fin N) := ((nonDPSet N d).erase u).erase v
  have hu_nonDP : u ∈ nonDPSet N d := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
  have hv_nonDP : v ∈ nonDPSet N d := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
  have hv_erase : v ∈ (nonDPSet N d).erase u := Finset.mem_erase.mpr ⟨huv.symm, hv_nonDP⟩
  have huAc : u ∈ Aᶜ := Finset.mem_compl.mpr
    (fun h => Finset.notMem_erase u (nonDPSet N d) (Finset.mem_of_mem_erase h))
  have hvAc : v ∈ Aᶜ := Finset.mem_compl.mpr (Finset.notMem_erase v ((nonDPSet N d).erase u))
  have hAcard : A.card = M - 2 := by
    rw [Finset.card_erase_of_mem hv_erase, Finset.card_erase_of_mem hu_nonDP,
      card_nonDPSet (by omega)]
    omega
  have hcond := condProb_indep_of_restr A
    (P := fun g => (ancOnRestr A g u).card = k₁ ∧ (ancOnRestr A g v).card = k₂)
    (Q := fun h => h ⟨u, huAc⟩ = y ∧ h ⟨v, hvAc⟩ = y)
    ⟨fun _ => y, rfl, rfl⟩
    Fyy
    (Fyy.filter (fun f => (nonDPAnc d f u).card = k₁ ∧ (nonDPAnc d f v).card = k₂))
    (Finset.univ.filter (fun g : ↥A → Fin N =>
      (ancOnRestr A g u).card = k₁ ∧ (ancOnRestr A g v).card = k₂))
    (fun f => by simp [Fyy])
    (fun f => by
      simp only [Finset.mem_filter]
      refine and_congr_right fun hf => ?_
      obtain ⟨hfu, hfv⟩ := (Finset.mem_filter.mp hf).2
      have h1 : nonDPAnc d f u = ancOnRestr A (fun x : ↥A => f x.1) u := by
        rw [nonDPAnc_eq_branchAnc_of_dp_image hu hy hfv, branchAnc_eq_ancOn, ancOn_eq_ancOnRestr]
      have h2 : nonDPAnc d f v = ancOnRestr A (fun x : ↥A => f x.1) v := by
        rw [nonDPAnc_eq_branchAnc_of_dp_image hv hy hfu, branchAnc_eq_ancOn,
          Finset.erase_right_comm, ancOn_eq_ancOnRestr]
      rw [h1, h2])
    (fun g => by simp)
  rw [hcond, card_restr_ancOn_pair_card_eq hdN huv hu hv hk₁ hk₂ hk12, hAcard]
  rfl

end
end VowParallelCollision
