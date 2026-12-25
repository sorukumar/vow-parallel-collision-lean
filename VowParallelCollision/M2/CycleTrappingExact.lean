/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import VowParallelCollision.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Non-DP Cycle Trapping Probability and `N / d^2` Ceiling

Proves Theorem 3, conjuncts (i) and (ii):
- Exact finite-`N` identity `unifProb isTrapped = pTrapFormula N d`.
- Algebraic reduction `pTrapFormula N d = (1 - (d/N)^2) * pTrapA N d` and telescoping identity
  `1 - pTrapA N d = (d / N) * ∑_{k=1}^{N-d} qProd N d k`.
- Explicit ceiling `pTrapFormula N d ≤ N / d^2`.
-/

@[expose] public section

namespace VowParallelCollision

open scoped BigOperators Classical
noncomputable section

/-- Prefix survival product `∏_{j=1}^{k-1} (N - d - j) / N`. -/
def qProd (N d k : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 (k - 1), (((N - d - j : ℕ) : ℝ) / (N : ℝ))

/-- Trapping probability conditional on a non-DP starting vertex (`pA` in `pTrapFormula`). -/
def pTrapA (N d : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (N - d), qProd N d k * ((k : ℝ) / (N : ℝ))

/-- Trapping probability conditional on a DP starting vertex (`pB` in `pTrapFormula`). -/
def pTrapB (N d : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (N - d + 1),
    (∏ j ∈ Finset.Icc 1 (k - 1), (((N - d - j + 1 : ℕ) : ℝ) / (N : ℝ))) *
      (((k - 1 : ℕ) : ℝ) / (N : ℝ))

lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hle : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa hle
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hih : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hle hih hfs hga

lemma card_dp_fin {N d : ℕ} (hd : d ≤ N) :
    (Finset.univ.filter (fun x : Fin N => x.val < d)).card = d := by
  let e : {x : Fin N // x ∈ Finset.univ.filter (fun x : Fin N => x.val < d)} ≃ Fin d :=
    { toFun := fun x => ⟨x.1.val, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun i => ⟨⟨i.val, lt_of_lt_of_le i.isLt hd⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => by ext; rfl
      right_inv := fun ⟨_, _⟩ => by ext; rfl }
  have hc := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_fin] at hc
  exact hc

lemma card_nonDP_fin {N d : ℕ} (hd : d ≤ N) :
    (Finset.univ.filter (fun x : Fin N => d ≤ x.val)).card = N - d := by
  have hcomp := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N))) (p := fun x : Fin N => x.val < d)
  have hnot : Finset.univ.filter (fun x : Fin N => ¬ x.val < d) =
      Finset.univ.filter (fun x : Fin N => d ≤ x.val) := by
    ext x; simp
  rw [card_dp_fin hd, hnot, Finset.card_univ, Fintype.card_fin] at hcomp
  omega

lemma pTrapFormula_eq_parts (N d : ℕ) :
    pTrapFormula N d = (((N - d : ℕ) : ℝ) / (N : ℝ)) * pTrapA N d + ((d : ℝ) / (N : ℝ)) * pTrapB N d :=
  rfl

lemma qProd_nonneg (N d k : ℕ) : 0 ≤ qProd N d k := by
  unfold qProd
  exact Finset.prod_nonneg (fun _ _ => by positivity)

lemma qProd_one (N d : ℕ) : qProd N d 1 = 1 := by
  simp [qProd]

lemma qProd_succ (N d k : ℕ) (hk : 1 ≤ k) :
    qProd N d (k + 1) = qProd N d k * (((N - d - k : ℕ) : ℝ) / (N : ℝ)) := by
  unfold qProd
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub]
  have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : k ∉ Finset.Icc 1 (k - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.prod_insert hnotmem, mul_comm]

lemma qProd_top_eq_zero (N d : ℕ) (hM : 1 ≤ N - d) : qProd N d (N - d + 1) = 0 := by
  rw [qProd_succ N d (N - d) hM]
  simp

/-- Exact algebraic relation `pTrapB N d = ((N - d) / N) * pTrapA N d`. -/
lemma pTrapB_eq_mul_pTrapA (N d : ℕ) :
    pTrapB N d = (((N - d : ℕ) : ℝ) / (N : ℝ)) * pTrapA N d := by
  unfold pTrapB pTrapA
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro a _ b _ hab
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨k - 1, ?_, by omega⟩
    simp only [Finset.mem_Icc]
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    have hk1 : k + 1 - 1 = k := by omega
    rw [hk1]
    have hprod :
        ∏ j ∈ Finset.Icc 1 k, (((N - d - j + 1 : ℕ) : ℝ) / (N : ℝ)) =
          (((N - d : ℕ) : ℝ) / (N : ℝ)) * qProd N d k := by
      have hIcc : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 k := by simp
      rw [hIcc, Finset.prod_insert hnotmem]
      have hfirst : N - d - 1 + 1 = N - d := by omega
      rw [hfirst]
      congr 1
      unfold qProd
      symm
      refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Icc] at hj ⊢
        omega
      · intro a _ b _ hab
        omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        refine ⟨j - 1, ?_, by omega⟩
        simp only [Finset.mem_Icc]
        omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        have heq : N - d - (j + 1) + 1 = N - d - j := by omega
        rw [heq]
    rw [hprod]
    ring

/-- Reduced form `pTrapFormula N d = (1 - (d / N)^2) * pTrapA N d`. -/
lemma pTrapFormula_eq_one_sub_sq_mul_pTrapA {N d : ℕ} (hN : 1 ≤ N) (hd : d ≤ N) :
    pTrapFormula N d = (1 - ((d : ℝ) / (N : ℝ)) ^ 2) * pTrapA N d := by
  rw [pTrapFormula_eq_parts, pTrapB_eq_mul_pTrapA]
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hcast : ((N - d : ℕ) : ℝ) = (N : ℝ) - (d : ℝ) := Nat.cast_sub hd
  rw [hcast]
  field_simp [hN0]
  ring

/-- Telescoping complement identity: `1 - pTrapA N d = (d / N) * ∑_{k=1}^{N-d} qProd N d k`
whenever `d < N`. -/
lemma one_sub_pTrapA_eq {N d : ℕ} (hd : d < N) :
    1 - pTrapA N d = ((d : ℝ) / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 (N - d), qProd N d k := by
  have hN : 1 ≤ N := by omega
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hM : 1 ≤ N - d := by omega
  have hstep : ∀ k ∈ Finset.Icc 1 (N - d),
      qProd N d k - qProd N d (k + 1) =
        qProd N d k * ((k : ℝ) / (N : ℝ)) + ((d : ℝ) / (N : ℝ)) * qProd N d k := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    rw [qProd_succ N d k hk.1]
    have hdk : d + k ≤ N := by omega
    have hsub : ((N - d - k : ℕ) : ℝ) = (N : ℝ) - (d : ℝ) - (k : ℝ) := by
      have : N - d - k = N - (d + k) := by omega
      rw [this, Nat.cast_sub hdk, Nat.cast_add]
      ring
    rw [hsub]
    field_simp [hN0]
    ring
  have hsum := Finset.sum_congr rfl hstep
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have htel :
      ∑ k ∈ Finset.Icc 1 (N - d), (qProd N d k - qProd N d (k + 1)) =
        qProd N d 1 - qProd N d (N - d + 1) := by
    have hshift :
        ∑ k ∈ Finset.Icc 1 (N - d), (qProd N d k - qProd N d (k + 1)) =
          ∑ k ∈ Finset.range (N - d), (qProd N d (k + 1) - qProd N d (k + 2)) := by
      symm
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_range] at hk
        simp only [Finset.mem_Icc]
        omega
      · intro a _ b _ hab; omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _
        rfl
    rw [hshift]
    have hrange := Finset.sum_range_sub' (fun k => qProd N d (k + 1)) (N - d)
    simpa [Nat.zero_add] using hrange
  rw [htel, qProd_one, qProd_top_eq_zero N d hM, sub_zero] at hsum
  unfold pTrapA
  linarith

lemma pTrapA_nonneg (N d : ℕ) : 0 ≤ pTrapA N d := by
  unfold pTrapA
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (qProd_nonneg N d k) (by positivity))

lemma pTrapA_le_one {N d : ℕ} (hd : d ≤ N) : pTrapA N d ≤ 1 := by
  by_cases hlt : d < N
  · have h := one_sub_pTrapA_eq hlt
    have hnn : 0 ≤ ((d : ℝ) / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 (N - d), qProd N d k :=
      mul_nonneg (by positivity) (Finset.sum_nonneg (fun k _ => qProd_nonneg N d k))
    linarith
  · have heq : d = N := by omega
    subst heq
    simp [pTrapA]

/-! ### Exact deferred-decisions count for `isTrapped` -/

/-- The walk from `x₀` repeats for the first time at step `k` while staying outside the DP set. -/
def firstRepeatAt {N : ℕ} (d k : ℕ) (f : Fin N → Fin N) (x₀ : Fin N) : Prop :=
  1 ≤ k ∧ k ≤ N - d ∧
    (∀ i < k, d ≤ (f^[i] x₀).val) ∧
    (∀ i < k, ∀ j < k, i ≠ j → f^[i] x₀ ≠ f^[j] x₀) ∧
    (∃ j < k, f^[k] x₀ = f^[j] x₀)

private lemma isTrapped_iff_exists_firstRepeatAt {N d : ℕ} (hd : d ≤ N) (f : Fin N → Fin N)
    {x₀ : Fin N} (hx₀ : d ≤ x₀.val) :
    isTrapped d f x₀ ↔ ∃ k ∈ Finset.Icc 1 (N - d), firstRepeatAt d k f x₀ := by
  constructor
  · intro htrap
    have hall : ∀ t : ℕ, d ≤ (f^[t] x₀).val := by
      intro t
      cases t with
      | zero => simpa using hx₀
      | succ t' => exact htrap (t' + 1) (Nat.succ_pos t')
    let M := N - d
    let U := {x : Fin N // x ∈ Finset.univ.filter (fun x : Fin N => d ≤ x.val)}
    have hUcard : Fintype.card U = M := by
      rw [Fintype.card_coe]
      exact card_nonDP_fin hd
    have hlt : Fintype.card U < Fintype.card (Fin (M + 1)) := by
      rw [hUcard, Fintype.card_fin]; omega
    let g : Fin (M + 1) → U := fun i =>
      ⟨f^[i.val] x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall i.val⟩⟩
    obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hlt
    have heqv : f^[a.val] x₀ = f^[b.val] x₀ := congrArg Subtype.val heq
    have hex : ∃ k : ℕ, 1 ≤ k ∧ ∃ j < k, f^[k] x₀ = f^[j] x₀ := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
      · exact ⟨b.val, by omega, a.val, h, heqv.symm⟩
      · exact ⟨a.val, by omega, b.val, h, heqv⟩
    classical
    let k := Nat.find hex
    have hk_spec : 1 ≤ k ∧ ∃ j < k, f^[k] x₀ = f^[j] x₀ := Nat.find_spec hex
    have hk_min : ∀ m < k, ¬ (1 ≤ m ∧ ∃ j < m, f^[m] x₀ = f^[j] x₀) :=
      fun m hm => Nat.find_min hex hm
    have hk_le : k ≤ M := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
      · exact le_trans (Nat.find_min' hex ⟨by omega, a.val, h, heqv.symm⟩) (Nat.lt_succ_iff.mp b.isLt)
      · exact le_trans (Nat.find_min' hex ⟨by omega, b.val, h, heqv⟩) (Nat.lt_succ_iff.mp a.isLt)
    refine ⟨k, Finset.mem_Icc.mpr ⟨hk_spec.1, hk_le⟩, hk_spec.1, hk_le,
      fun i _ => hall i, ?_, hk_spec.2⟩
    intro i hi j hj hij heqij
    rcases lt_or_gt_of_ne hij with hltij | hltji
    · exact hk_min j hj ⟨by omega, i, hltij, heqij.symm⟩
    · exact hk_min i hi ⟨by omega, j, hltji, heqij⟩
  · rintro ⟨k, _, _, _, hall, _, ⟨j, hjk, heq⟩⟩
    have hstay : ∀ t : ℕ, ∃ r < k, f^[t] x₀ = f^[r] x₀ := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        by_cases htk : t < k
        · exact ⟨t, htk, rfl⟩
        · have ht_ge : k ≤ t := Nat.not_lt.mp htk
          have hlt' : t - k + j < t := by omega
          obtain ⟨r, hrk, hr⟩ := ih (t - k + j) hlt'
          refine ⟨r, hrk, ?_⟩
          have hsplit : t = (t - k) + k := by omega
          conv_lhs => rw [hsplit]
          rw [Function.iterate_add_apply, heq, ← Function.iterate_add_apply]
          exact hr
    intro t _
    obtain ⟨r, hrk, hr⟩ := hstay t
    rw [hr]
    exact hall r hrk

private lemma firstRepeatAt_disjoint {N d k₁ k₂ : ℕ} {f : Fin N → Fin N} {x₀ : Fin N}
    (h1 : firstRepeatAt d k₁ f x₀) (h2 : firstRepeatAt d k₂ f x₀) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨j, hjk₁, heq⟩ := h1.2.2.2.2
    exact h2.2.2.2.1 k₁ hlt j (lt_trans hjk₁ hlt) (ne_of_gt hjk₁) heq
  · obtain ⟨j, hjk₂, heq⟩ := h2.2.2.2.2
    exact h1.2.2.2.1 k₂ hgt j (lt_trans hjk₂ hgt) (ne_of_gt hjk₂) heq

/-- Valid distinct non-DP walk prefixes of length `k` starting at `x₀`. -/
private def validWalks {N : ℕ} (d k : ℕ) (x₀ : Fin N) : Finset (Fin k → Fin N) :=
  Finset.univ.filter (fun w : Fin k → Fin N =>
    (∀ h : 0 < k, w ⟨0, h⟩ = x₀) ∧ (∀ i : Fin k, d ≤ (w i).val) ∧ Function.Injective w)

private lemma card_validWalks {N d : ℕ} (hd : d ≤ N) {x₀ : Fin N} (hx₀ : d ≤ x₀.val) :
    ∀ k : ℕ, 1 ≤ k → k ≤ N - d →
      (validWalks d k x₀).card = ∏ j ∈ Finset.Icc 1 (k - 1), (N - d - j) := by
  intro k hk1 hkM
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have huniq : validWalks d 1 x₀ = {fun _ => x₀} := by
        ext w
        simp only [validWalks, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨h0, _, _⟩
          ext i
          have hi : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim i _
          rw [hi, h0 Nat.zero_lt_one]
        · rintro rfl
          exact ⟨fun _ => rfl, fun _ => hx₀, fun a b _ => Subsingleton.elim a b⟩
      rw [huniq]
      simp
    | succ m' =>
      set k := m' + 1
      have hk1' : 1 ≤ k := by omega
      have hkM' : k ≤ N - d := by omega
      have hih := ih hk1' hkM'
      let nonDP : Finset (Fin N) := Finset.univ.filter (fun x : Fin N => d ≤ x.val)
      have hnonDP_card : nonDP.card = N - d := card_nonDP_fin hd
      let extW (w0 : Fin k → Fin N) (y : Fin N) : Fin (k + 1) → Fin N :=
        fun i => if hi : i.val < k then w0 ⟨i.val, hi⟩ else y
      let e : {w : Fin (k + 1) → Fin N // w ∈ validWalks d (k + 1) x₀} ≃
          Σ w : {w : Fin k → Fin N // w ∈ validWalks d k x₀},
            {y : Fin N // y ∈ nonDP \ Finset.univ.image w.1} :=
        { toFun := fun ⟨w, hw⟩ =>
            let hw' := (Finset.mem_filter.mp hw).2
            let w0 : Fin k → Fin N := fun i => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
            have hw0 : w0 ∈ validWalks d k x₀ := by
              simp only [validWalks, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨fun _ => hw'.1 (Nat.zero_lt_succ k),
                fun i => hw'.2.1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, fun a b hab => ?_⟩
              have := congrArg Fin.val (hw'.2.2 hab)
              exact Fin.ext this
            have hy : w ⟨k, Nat.lt_succ_self k⟩ ∈ nonDP \ Finset.univ.image w0 := by
              rw [Finset.mem_sdiff, Finset.mem_image]
              refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'.2.1 ⟨k, Nat.lt_succ_self k⟩⟩, ?_⟩
              rintro ⟨i, _, hi⟩
              have := congrArg Fin.val (hw'.2.2 hi)
              dsimp at this
              omega
            ⟨⟨w0, hw0⟩, ⟨w ⟨k, Nat.lt_succ_self k⟩, hy⟩⟩
          invFun := fun ⟨⟨w0, hw0⟩, ⟨y, hy⟩⟩ =>
            let hw0' := (Finset.mem_filter.mp hw0).2
            have hw : extW w0 y ∈ validWalks d (k + 1) x₀ := by
              simp only [validWalks, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨?_, ?_, ?_⟩
              · intro _
                simp only [extW, show (0 : ℕ) < k by omega, ↓reduceDIte]
                exact hw0'.1 (by omega)
              · intro i
                dsimp only [extW]
                split_ifs with hi
                · exact hw0'.2.1 ⟨i.val, hi⟩
                · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
              · intro a b hab
                dsimp only [extW] at hab
                by_cases ha : a.val < k <;> by_cases hb : b.val < k
                · simp only [ha, hb, ↓reduceDIte] at hab
                  exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) (hw0'.2.2 hab))
                · simp only [ha, hb, ↓reduceDIte] at hab
                  exfalso
                  exact (Finset.mem_sdiff.mp hy).2
                    (Finset.mem_image.mpr ⟨⟨a.val, ha⟩, Finset.mem_univ _, hab⟩)
                · simp only [ha, hb, ↓reduceDIte] at hab
                  exfalso
                  exact (Finset.mem_sdiff.mp hy).2
                    (Finset.mem_image.mpr ⟨⟨b.val, hb⟩, Finset.mem_univ _, hab.symm⟩)
                · exact Fin.ext (by omega)
            ⟨extW w0 y, hw⟩
          left_inv := fun ⟨w, _⟩ => by
            apply Subtype.ext
            funext i
            dsimp only [extW]
            split_ifs with hi
            · rfl
            · have hik : i.val = k := by omega
              exact congrArg w (Fin.ext hik.symm)
          right_inv := fun ⟨⟨w0, _⟩, ⟨y, _⟩⟩ => by
            have hw0_eq : (fun i : Fin k => extW w0 y ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = w0 := by
              funext i; dsimp only [extW]; simp [i.isLt]
            refine Sigma.ext (Subtype.ext hw0_eq) ?_
            have hrec : ∀ {w₁ w₂ : {w : Fin k → Fin N // w ∈ validWalks d k x₀}}
                (h : w₁ = w₂) (y₁ : {y : Fin N // y ∈ nonDP \ Finset.univ.image w₁.1})
                (y₂ : {y : Fin N // y ∈ nonDP \ Finset.univ.image w₂.1}),
                y₁.1 = y₂.1 → HEq y₁ y₂ := by
              intro w₁ w₂ h y₁ y₂ hy; subst h; exact heq_of_eq (Subtype.ext hy)
            refine hrec (Subtype.ext hw0_eq) _ _ ?_
            dsimp only [extW]
            simp }
      have hcard := Fintype.card_congr e
      rw [Fintype.card_coe, Fintype.card_sigma] at hcard
      rw [hcard]
      refine (Finset.sum_congr rfl (g := fun _ => N - d - k) ?_).trans ?_
      · rintro ⟨w, hw⟩ _
        have hw' := (Finset.mem_filter.mp hw).2
        have hsub : Finset.univ.image w ⊆ nonDP := by
          intro z hz
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'.2.1 i⟩
        have hval : (nonDP \ Finset.univ.image w).card = N - d - k := by
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ hw'.2.2,
            Finset.card_univ, Fintype.card_fin, hnonDP_card]
        rw [← hval]
        convert Fintype.card_coe (nonDP \ Finset.univ.image w)
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, hih]
        have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : k ∉ Finset.Icc 1 (k - 1) := by rw [Finset.mem_Icc]; omega
        have hsub : k + 1 - 1 = k := by omega
        rw [hsub, hIcc, Finset.prod_insert hnotmem, mul_comm]

private lemma card_firstRepeatAt {N d k : ℕ} (hd : d ≤ N) {x₀ : Fin N} (hx₀ : d ≤ x₀.val)
    (hk1 : 1 ≤ k) (hkM : k ≤ N - d) :
    (Finset.univ.filter (fun f : Fin N → Fin N => firstRepeatAt d k f x₀)).card =
      (∏ j ∈ Finset.Icc 1 (k - 1), (N - d - j)) * k * N ^ (N - k) := by
  classical
  let W := {w : Fin k → Fin N // w ∈ validWalks d k x₀}
  let Rest (w : W) := {z : Fin N // z ∉ Finset.univ.image w.1} → Fin N
  let mkFun (w : Fin k → Fin N) (j : Fin k) (r : {z : Fin N // z ∉ Finset.univ.image w} → Fin N) :
      Fin N → Fin N := fun z =>
    if hz : z ∈ Finset.univ.image w then
      let i : Fin k := Classical.choose (Finset.mem_image.mp hz)
      if hi : i.val + 1 < k then w ⟨i.val + 1, hi⟩ else w j
    else r ⟨z, hz⟩
  have hmk_apply : ∀ (w : Fin k → Fin N) (hw : Function.Injective w) (j : Fin k)
      (r : {z : Fin N // z ∉ Finset.univ.image w} → Fin N) (i : Fin k),
      mkFun w j r (w i) = if hi : i.val + 1 < k then w ⟨i.val + 1, hi⟩ else w j := by
    intro w hw j r i
    have hz : w i ∈ Finset.univ.image w := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    simp only [mkFun, hz, ↓reduceDIte]
    have hch : Classical.choose (Finset.mem_image.mp hz) = i :=
      hw (Classical.choose_spec (Finset.mem_image.mp hz)).2
    rw [hch]
  have hmk_iter : ∀ (w : Fin k → Fin N) (hw0 : w ⟨0, hk1⟩ = x₀) (hwinj : Function.Injective w)
      (j : Fin k) (r : {z : Fin N // z ∉ Finset.univ.image w} → Fin N) (t : ℕ) (ht : t < k),
      (mkFun w j r)^[t] x₀ = w ⟨t, ht⟩ := by
    intro w hw0 hwinj j r t
    induction t with
    | zero =>
      intro ht
      simp only [Function.iterate_zero_apply]
      exact hw0.symm
    | succ t ih =>
      intro ht
      rw [Function.iterate_succ_apply', ih (by omega), hmk_apply w hwinj j r ⟨t, by omega⟩]
      simp [ht]
  have hmk_top : ∀ (w : Fin k → Fin N) (hw0 : w ⟨0, hk1⟩ = x₀) (hwinj : Function.Injective w)
      (j : Fin k) (r : {z : Fin N // z ∉ Finset.univ.image w} → Fin N),
      (mkFun w j r)^[k] x₀ = w j := by
    intro w hw0 hwinj j r
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq]
    rw [Function.iterate_succ_apply', hmk_iter w hw0 hwinj j r (k - 1) (by omega),
      hmk_apply w hwinj j r ⟨k - 1, by omega⟩]
    have hnot : ¬ ((k - 1) + 1 < k) := by omega
    simp [hnot]
  let e : {f : Fin N → Fin N // f ∈ Finset.univ.filter (fun f : Fin N → Fin N => firstRepeatAt d k f x₀)} ≃
      Σ w : W, Fin k × Rest w :=
    { toFun := fun ⟨f, hf⟩ =>
        let hfr := (Finset.mem_filter.mp hf).2
        let w : Fin k → Fin N := fun i => f^[i.val] x₀
        have hw : w ∈ validWalks d k x₀ := by
          simp only [validWalks, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun _ => rfl, fun i => hfr.2.2.1 i.val i.isLt, fun a b hab => ?_⟩
          by_contra hne
          exact hfr.2.2.2.1 a.val a.isLt b.val b.isLt (Fin.val_ne_of_ne hne) hab
        let j : Fin k := ⟨Classical.choose hfr.2.2.2.2, (Classical.choose_spec hfr.2.2.2.2).1⟩
        ⟨⟨w, hw⟩, (j, fun z => f z.1)⟩
      invFun := fun ⟨⟨w, hw⟩, (j, r)⟩ =>
        let hw' := (Finset.mem_filter.mp hw).2
        have hiter := hmk_iter w (hw'.1 hk1) hw'.2.2 j r
        have hfk := hmk_top w (hw'.1 hk1) hw'.2.2 j r
        have hfr : firstRepeatAt d k (mkFun w j r) x₀ := by
          refine ⟨hk1, hkM, ?_, ?_, ?_⟩
          · intro i hi; rw [hiter i hi]; exact hw'.2.1 ⟨i, hi⟩
          · intro a ha b hb hab heq
            rw [hiter a ha, hiter b hb] at heq
            exact hab (congrArg Fin.val (hw'.2.2 heq))
          · exact ⟨j.val, j.isLt, by rw [hfk, hiter j.val j.isLt]⟩
        ⟨mkFun w j r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfr⟩⟩
      left_inv := fun ⟨f, hf⟩ => by
        have hfr := (Finset.mem_filter.mp hf).2
        apply Subtype.ext
        funext z
        dsimp only [mkFun]
        by_cases hz : z ∈ Finset.univ.image (fun i : Fin k => f^[i.val] x₀)
        · simp only [hz, ↓reduceDIte]
          set i : Fin k := Classical.choose (Finset.mem_image.mp hz)
          have hwi : f^[i.val] x₀ = z := (Classical.choose_spec (Finset.mem_image.mp hz)).2
          split_ifs with hi
          · rw [← hwi]
            exact Function.iterate_succ_apply' f i.val x₀
          · have hik : i.val + 1 = k := by omega
            rw [← hwi, ← Function.iterate_succ_apply' f i.val x₀]
            change f^[Classical.choose hfr.2.2.2.2] x₀ = f^[i.val + 1] x₀
            rw [hik]
            exact (Classical.choose_spec hfr.2.2.2.2).2.symm
        · simp only [hz, ↓reduceDIte]
      right_inv := fun ⟨⟨w, hw⟩, (j, r)⟩ => by
        have hw' := (Finset.mem_filter.mp hw).2
        have hiter := hmk_iter w (hw'.1 hk1) hw'.2.2 j r
        have hfk := hmk_top w (hw'.1 hk1) hw'.2.2 j r
        have hw_eq : (fun i : Fin k => (mkFun w j r)^[i.val] x₀) = w := by
          funext i; exact hiter i.val i.isLt
        refine Sigma.ext (Subtype.ext hw_eq) ?_
        have hrec : ∀ {w₁ w₂ : W} (h : w₁ = w₂) (j₁ : Fin k) (r₁ : Rest w₁)
            (j₂ : Fin k) (r₂ : Rest w₂),
            j₁ = j₂ → (∀ (z : Fin N) (hz₁ : z ∉ Finset.univ.image w₁.1)
              (hz₂ : z ∉ Finset.univ.image w₂.1), r₁ ⟨z, hz₁⟩ = r₂ ⟨z, hz₂⟩) →
            HEq (j₁, r₁) (j₂, r₂) := by
          intro w₁ w₂ h j₁ r₁ j₂ r₂ hj hr
          subst h
          apply heq_of_eq
          refine Prod.ext hj ?_
          funext ⟨z, hz⟩
          exact hr z hz hz
        refine hrec (Subtype.ext hw_eq) _ _ j r ?_ ?_
        · apply Fin.ext
          dsimp only
          generalize_proofs hpf
          have hspec := Classical.choose_spec hpf
          have heq : w j = w ⟨Classical.choose hpf, hspec.1⟩ :=
            hfk.symm.trans (hspec.2.trans (hiter _ hspec.1))
          exact (congrArg Fin.val (hw'.2.2 heq)).symm
        · intro z _ hz₂
          simp only [mkFun, hz₂, ↓reduceDIte] }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_sigma] at hcard
  have hfib : ∀ w : W, Fintype.card (Fin k × Rest w) = k * N ^ (N - k) := by
    intro ⟨w, hw⟩
    have hw' := (Finset.mem_filter.mp hw).2
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin]
    have hcomp : Fintype.card {z : Fin N // z ∉ Finset.univ.image w} = N - k := by
      let ecomp : {z : Fin N // z ∉ Finset.univ.image w} ≃
          {z : Fin N // z ∈ Finset.univ \ Finset.univ.image w} :=
        { toFun := fun ⟨z, hz⟩ => ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩⟩
          invFun := fun ⟨z, hz⟩ => ⟨z, (Finset.mem_sdiff.mp hz).2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [Fintype.card_congr ecomp, Fintype.card_coe,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ hw'.2.2, Finset.card_univ, Fintype.card_fin]
    rw [hcomp]
  simp_rw [hfib] at hcard
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
    card_validWalks hd hx₀ k hk1 hkM] at hcard
  rw [hcard, mul_assoc]

private lemma card_trapped_fixed_nonDP {N d : ℕ} (hN : 1 ≤ N) (hd : d ≤ N)
    {x₀ : Fin N} (hx₀ : d ≤ x₀.val) :
    ((Finset.univ.filter (fun f : Fin N → Fin N => isTrapped d f x₀)).card : ℝ) / ((N : ℝ) ^ N) =
      pTrapA N d := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hbi : Finset.univ.filter (fun f : Fin N → Fin N => isTrapped d f x₀) =
      (Finset.Icc 1 (N - d)).biUnion (fun k =>
        Finset.univ.filter (fun f : Fin N → Fin N => firstRepeatAt d k f x₀)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact isTrapped_iff_exists_firstRepeatAt hd f hx₀
  rw [hbi, Finset.card_biUnion]
  · rw [Nat.cast_sum, Finset.sum_div]
    unfold pTrapA
    refine Finset.sum_congr rfl (fun k hk => ?_)
    simp only [Finset.mem_Icc] at hk
    rw [card_firstRepeatAt hd hx₀ hk.1 hk.2]
    push_cast
    unfold qProd
    rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc]
    have hcard_Icc : k - 1 + 1 - 1 = k - 1 := by omega
    rw [hcard_Icc]
    have hpow : (N : ℝ) ^ N = (N : ℝ) ^ (k - 1) * (N : ℝ) * (N : ℝ) ^ (N - k) := by
      rw [← pow_succ, ← pow_add]
      congr 1
      omega
    rw [hpow]
    field_simp [hN0]
  · intro k₁ _ k₂ _ hne
    exact Finset.disjoint_left.mpr (fun f hf1 hf2 =>
      hne (firstRepeatAt_disjoint (Finset.mem_filter.mp hf1).2 (Finset.mem_filter.mp hf2).2))

private lemma isTrapped_update_of_lt {N d : ℕ} {f : Fin N → Fin N} {x₀ y a : Fin N}
    (hx₀ : x₀.val < d) (hy : d ≤ y.val) :
    isTrapped d (Function.update f x₀ a) y ↔ isTrapped d f y := by
  have haux : ∀ (g : Fin N → Fin N) (b : Fin N),
      isTrapped d g y → isTrapped d (Function.update g x₀ b) y := by
    intro g b hg
    have hiter : ∀ t : ℕ, (Function.update g x₀ b)^[t] y = g^[t] y := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        have hne : g^[t] y ≠ x₀ := by
          intro heq
          have hge : d ≤ (g^[t] y).val := by
            cases t with
            | zero => simpa using hy
            | succ t' => exact hg (t' + 1) (Nat.succ_pos t')
          rw [heq] at hge
          omega
        exact Function.update_of_ne hne b g
    intro t ht
    rw [hiter t]
    exact hg t ht
  constructor
  · intro h
    have := haux (Function.update f x₀ a) (f x₀) h
    simpa [Function.update_idem, Function.update_eq_self] using this
  · exact haux f a

private lemma card_trapped_fixed_DP {N d : ℕ} (hN : 1 ≤ N) (hd : d ≤ N)
    {x₀ : Fin N} (hx₀ : x₀.val < d) :
    ((Finset.univ.filter (fun f : Fin N → Fin N => isTrapped d f x₀)).card : ℝ) / ((N : ℝ) ^ N) =
      pTrapB N d := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  rw [pTrapB_eq_mul_pTrapA]
  let nonDP : Finset (Fin N) := Finset.univ.filter (fun y : Fin N => d ≤ y.val)
  have hbi : Finset.univ.filter (fun f : Fin N → Fin N => isTrapped d f x₀) =
      nonDP.biUnion (fun y => Finset.univ.filter (fun f : Fin N → Fin N => f x₀ = y ∧ isTrapped d f y)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, nonDP]
    constructor
    · intro h
      refine ⟨f x₀, h 1 le_rfl, rfl, fun t ht => ?_⟩
      simpa [Function.iterate_succ_apply] using h (t + 1) (by omega)
    · rintro ⟨y, hy, hfx, hty⟩ t ht
      cases t with
      | zero => omega
      | succ t' =>
        rw [Function.iterate_succ_apply, hfx]
        cases t' with
        | zero => simpa using hy
        | succ t'' => exact hty (t'' + 1) (Nat.succ_pos t'')
  have hdisj : Set.PairwiseDisjoint (nonDP : Set (Fin N))
      (fun y => Finset.univ.filter (fun f : Fin N → Fin N => f x₀ = y ∧ isTrapped d f y)) := by
    intro y₁ _ y₂ _ hne
    exact Finset.disjoint_left.mpr (fun f hf1 hf2 =>
      hne ((Finset.mem_filter.mp hf1).2.1.symm.trans (Finset.mem_filter.mp hf2).2.1))
  have hfib_mul : ∀ y ∈ nonDP,
      N * (Finset.univ.filter (fun f : Fin N → Fin N => f x₀ = y ∧ isTrapped d f y)).card =
        (Finset.univ.filter (fun f : Fin N → Fin N => isTrapped d f y)).card := by
    intro y hy
    have hy' : d ≤ y.val := (Finset.mem_filter.mp hy).2
    let e : (Fin N × {f : Fin N → Fin N // f ∈ Finset.univ.filter (fun f => f x₀ = y ∧ isTrapped d f y)}) ≃
        {f : Fin N → Fin N // f ∈ Finset.univ.filter (fun f => isTrapped d f y)} :=
      { toFun := fun ⟨a, ⟨f, hf⟩⟩ =>
          ⟨Function.update f x₀ a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (isTrapped_update_of_lt hx₀ hy').mpr (Finset.mem_filter.mp hf).2.2⟩⟩
        invFun := fun ⟨f, hf⟩ =>
          ⟨f x₀, ⟨Function.update f x₀ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Function.update_self x₀ y f, (isTrapped_update_of_lt hx₀ hy').mpr (Finset.mem_filter.mp hf).2⟩⟩⟩
        left_inv := fun ⟨a, ⟨f, hf⟩⟩ => by
          refine Prod.ext (Function.update_self x₀ a f) ?_
          ext z
          simp only [Function.update_idem]
          by_cases hzx : z = x₀
          · subst hzx; rw [Function.update_self, (Finset.mem_filter.mp hf).2.1]
          · rw [Function.update_of_ne hzx]
        right_inv := fun ⟨f, _⟩ => by
          ext z
          simp [Function.update_idem, Function.update_eq_self] }
    have hc := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe] at hc
    exact hc
  rw [hbi, Finset.card_biUnion hdisj, Nat.cast_sum, Finset.sum_div]
  have hterm : ∀ y ∈ nonDP,
      ((Finset.univ.filter (fun f : Fin N → Fin N => f x₀ = y ∧ isTrapped d f y)).card : ℝ) / ((N : ℝ) ^ N) =
        pTrapA N d / (N : ℝ) := by
    intro y hy
    have hy' : d ≤ y.val := (Finset.mem_filter.mp hy).2
    have hm : (N : ℝ) * ((Finset.univ.filter (fun f : Fin N → Fin N => f x₀ = y ∧ isTrapped d f y)).card : ℝ) =
        ((Finset.univ.filter (fun f : Fin N → Fin N => isTrapped d f y)).card : ℝ) := by
      exact_mod_cast hfib_mul y hy
    have hp := card_trapped_fixed_nonDP hN hd hy'
    rw [← hp, ← hm]
    field_simp [hN0]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_nonDP_fin hd]
  ring

/-- **Theorem 3 (conjunct 1).** Exact Step-1 non-DP cycle trapping probability. -/
theorem unifProb_isTrapped_eq_pTrapFormula (N d : ℕ) (hN : 1 ≤ N) (hd : d ≤ N) :
    unifProb (fun p : (Fin N → Fin N) × Fin N => isTrapped d p.1 p.2) = pTrapFormula N d := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  unfold unifProb
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
  have hcard :
      (Finset.univ.filter (fun p : (Fin N → Fin N) × Fin N => isTrapped d p.1 p.2)).card =
        ∑ x₀ : Fin N, (Finset.univ.filter (fun f : Fin N → Fin N => isTrapped d f x₀)).card := by
    rw [Finset.card_filter]
    have h1 : (Finset.univ : Finset ((Fin N → Fin N) × Fin N)) =
        Finset.univ ×ˢ Finset.univ := (Finset.univ_product_univ).symm
    rw [h1, Finset.sum_product_right]
    refine Finset.sum_congr rfl (fun x₀ _ => ?_)
    rw [Finset.card_filter]
  rw [hcard, Nat.cast_sum, Finset.sum_div]
  have hsplit :
      ∑ x₀ : Fin N,
          ((Finset.univ.filter (fun f : Fin N → Fin N => isTrapped d f x₀)).card : ℝ) / ((N : ℝ) ^ N * (N : ℝ)) =
        (∑ x₀ ∈ Finset.univ.filter (fun x : Fin N => d ≤ x.val), pTrapA N d / (N : ℝ)) +
        (∑ x₀ ∈ Finset.univ.filter (fun x : Fin N => x.val < d), pTrapB N d / (N : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin N))) (p := fun x : Fin N => d ≤ x.val)]
    have hneg : Finset.univ.filter (fun x : Fin N => ¬ d ≤ x.val) =
        Finset.univ.filter (fun x : Fin N => x.val < d) := by
      ext x; simp
    rw [hneg]
    congr 1
    · refine Finset.sum_congr rfl (fun x₀ hx₀ => ?_)
      have hx := (Finset.mem_filter.mp hx₀).2
      rw [← div_div, card_trapped_fixed_nonDP hN hd hx]
    · refine Finset.sum_congr rfl (fun x₀ hx₀ => ?_)
      have hx := (Finset.mem_filter.mp hx₀).2
      rw [← div_div, card_trapped_fixed_DP hN hd hx]
  rw [hsplit, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_nonDP_fin hd, card_dp_fin hd, pTrapFormula_eq_parts]
  ring

/-! ### Explicit `N / d^2` ceiling -/

private lemma weighted_geom_sum_identity (r : ℝ) :
    ∀ M : ℕ, (1 - r) ^ 2 * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * r ^ (k - 1) =
      1 - ((M : ℝ) + 1) * r ^ M + (M : ℝ) * r ^ (M + 1) := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
    rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
    have hsub : M + 1 - 1 = M := by omega
    rw [hsub]
    push_cast
    ring

/-- **Theorem 3 (conjunct 2).** Explicit `N / d^2` ceiling on `pTrapFormula N d`. -/
theorem pTrapFormula_le_div_sq (N d : ℕ) (hd1 : 1 ≤ d) (hdN : d ≤ N) :
    pTrapFormula N d ≤ (N : ℝ) / (d : ℝ) ^ 2 := by
  have hN : 1 ≤ N := le_trans hd1 hdN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  let r : ℝ := ((N - d : ℕ) : ℝ) / (N : ℝ)
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_sub : 1 - r = (d : ℝ) / (N : ℝ) := by
    simp only [r]
    rw [Nat.cast_sub hdN]
    field_simp [hNpos.ne']
    ring
  have hq_le : ∀ k ∈ Finset.Icc 1 (N - d), qProd N d k ≤ r ^ (k - 1) := by
    intro k hk
    unfold qProd
    have hlen : (Finset.Icc 1 (k - 1)).card = k - 1 := by
      rw [Nat.card_Icc]; simp only [Finset.mem_Icc] at hk; omega
    calc ∏ j ∈ Finset.Icc 1 (k - 1), (((N - d - j : ℕ) : ℝ) / (N : ℝ))
        ≤ ∏ _j ∈ Finset.Icc 1 (k - 1), r := by
          refine prod_le_prod_nonneg (Finset.Icc 1 (k - 1)) (fun _ _ => by positivity) (fun j _ => ?_)
          apply div_le_div_of_nonneg_right _ hNpos.le
          exact_mod_cast Nat.sub_le (N - d) j
      _ = r ^ (k - 1) := by rw [Finset.prod_const, hlen]
  have hpA_le : pTrapA N d ≤ (N : ℝ) / (d : ℝ) ^ 2 := by
    unfold pTrapA
    have h1 : ∑ k ∈ Finset.Icc 1 (N - d), qProd N d k * ((k : ℝ) / (N : ℝ)) ≤
        (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 (N - d), (k : ℝ) * r ^ (k - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hqk := hq_le k hk
      calc qProd N d k * ((k : ℝ) / (N : ℝ))
          ≤ r ^ (k - 1) * ((k : ℝ) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hqk (by positivity)
        _ = (1 / (N : ℝ)) * ((k : ℝ) * r ^ (k - 1)) := by ring
    have h2 : ∑ k ∈ Finset.Icc 1 (N - d), (k : ℝ) * r ^ (k - 1) ≤ (N : ℝ) ^ 2 / (d : ℝ) ^ 2 := by
      have hid := weighted_geom_sum_identity r (N - d)
      have hrem : 0 ≤ r ^ (N - d) * (((N - d : ℕ) : ℝ) * (1 - r) + 1) :=
        mul_nonneg (pow_nonneg hr_nonneg _)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by rw [hr_sub]; positivity)) zero_le_one)
      have hle1 : (1 - r) ^ 2 * ∑ k ∈ Finset.Icc 1 (N - d), (k : ℝ) * r ^ (k - 1) ≤ 1 := by
        rw [hid, pow_succ]
        have hrew : 1 - (((N - d : ℕ) : ℝ) + 1) * r ^ (N - d) +
            ((N - d : ℕ) : ℝ) * (r ^ (N - d) * r) =
            1 - r ^ (N - d) * (((N - d : ℕ) : ℝ) * (1 - r) + 1) := by ring
        rw [hrew]
        linarith
      rw [hr_sub] at hle1
      have hsq_pos : (0 : ℝ) < ((d : ℝ) / (N : ℝ)) ^ 2 := by positivity
      have hdiv := (le_div_iff₀' hsq_pos).mpr hle1
      calc ∑ k ∈ Finset.Icc 1 (N - d), (k : ℝ) * r ^ (k - 1)
          ≤ 1 / ((d : ℝ) / (N : ℝ)) ^ 2 := hdiv
        _ = (N : ℝ) ^ 2 / (d : ℝ) ^ 2 := by field_simp [hNpos.ne', hdpos.ne']
    calc pTrapA N d
        ≤ (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 (N - d), (k : ℝ) * r ^ (k - 1) := h1
      _ ≤ (1 / (N : ℝ)) * ((N : ℝ) ^ 2 / (d : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (N : ℝ) / (d : ℝ) ^ 2 := by field_simp [hNpos.ne', hdpos.ne']
  rw [pTrapFormula_eq_one_sub_sq_mul_pTrapA hN hdN]
  have hfac : 1 - ((d : ℝ) / (N : ℝ)) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((d : ℝ) / (N : ℝ))]
  calc (1 - ((d : ℝ) / (N : ℝ)) ^ 2) * pTrapA N d
      ≤ 1 * pTrapA N d := mul_le_mul_of_nonneg_right hfac (pTrapA_nonneg N d)
    _ = pTrapA N d := one_mul _
    _ ≤ (N : ℝ) / (d : ℝ) ^ 2 := hpA_le

end
end VowParallelCollision
