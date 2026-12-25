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
public import VowParallelCollision.M3.JointTreeStirling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-`N` Golden-Collision SFP Lower Bound & `O(N^{3/2}/√w)` Corollary

Proves Theorem 5, conjuncts (1) and (4):
- Exact Cayley tree depth tail upper bound via Theorem 1 forests (`shallow_tree_markov_half`):
  at least `1 / 2` of all `k^{k - 2}` rooted Cayley trees on `k` vertices have at least `k / 2`
  vertices within distance `⌊3 √k⌋` of the root.
- Downstream walk survival (`downstream_walk_good_prob`): conditioned on `(S₁, S₂)` with
  `k₁ + k₂ ≤ N / 8`, at least `1 / 2` of `(q : R → U, y* : Fin N)` land in `U` and reach `D`
  within `L_y = (2 * N) / d` steps.
- Product-space injection into `Fcol` yielding the `1 / 2048` lower bound on `pGold`.
- Algebraic corollary `expWork / pGold ≤ 10^7 * N * √N / √w`.
-/

@[expose] public section

namespace VowParallelCollision

open scoped BigOperators Classical
noncomputable section

/-! ### Elementary probability inequalities -/

lemma one_sub_pow_ge_div {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    (n : ℝ) * p / (1 + (n : ℝ) * p) ≤ 1 - (1 - p) ^ n := by
  have hprod : (1 - p) ^ n * (1 + (n : ℝ) * p) ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1mp0 : 0 ≤ 1 - p := by linarith
      have hpow0 : 0 ≤ (1 - p) ^ n := pow_nonneg h1mp0 n
      have hstep : (1 - p) * (1 + ((n + 1 : ℕ) : ℝ) * p) ≤ 1 + (n : ℝ) * p := by
        push_cast
        have halg : (1 - p) * (1 + ((n : ℝ) + 1) * p) = 1 + (n : ℝ) * p - ((n : ℝ) + 1) * p ^ 2 := by ring
        have hnn : 0 ≤ ((n : ℝ) + 1) * p ^ 2 := by positivity
        linarith
      calc (1 - p) ^ (n + 1) * (1 + ((n + 1 : ℕ) : ℝ) * p)
          = (1 - p) ^ n * ((1 - p) * (1 + ((n + 1 : ℕ) : ℝ) * p)) := by rw [pow_succ]; ring
        _ ≤ (1 - p) ^ n * (1 + (n : ℝ) * p) := mul_le_mul_of_nonneg_left hstep hpow0
        _ ≤ 1 := ih
  have hden : 0 < 1 + (n : ℝ) * p := by positivity
  have hle : (1 - p) ^ n ≤ 1 / (1 + (n : ℝ) * p) := (le_div_iff₀ hden).mpr hprod
  have hrew : 1 - 1 / (1 + (n : ℝ) * p) = (n : ℝ) * p / (1 + (n : ℝ) * p) := by
    field_simp [hden.ne']; ring
  linarith

lemma div_one_add_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / (1 + a) ≤ b / (1 + b) := by
  have h1 : 0 < 1 + a := by linarith
  have h2 : 0 < 1 + b := by linarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

/-! ### Cayley tree depth tail and shallow-tree Markov half lemma -/

def isShallowForest {V : Type*} [Fintype V] (h : ℕ) (p : V → V ⊕ Unit) : Prop :=
  isSumForest p ∧
  ((Finset.univ.filter (fun x : V => ((sumStep p)^[h] (Sum.inl x)).isRight = false)).card : ℝ) ≤
    ((Fintype.card V + 1 : ℕ) : ℝ) / 2

private lemma sumStep_iterate_inr_stays {V R : Type*} (p : V → V ⊕ R) {z : V ⊕ R} {a b : ℕ}
    (ha : ((sumStep p)^[a] z).isRight = true) (hab : a ≤ b) :
    ((sumStep p)^[b] z).isRight = true := by
  have hsplit : b = (b - a) + a := by omega
  rw [hsplit, Function.iterate_add_apply]
  cases hz : (sumStep p)^[a] z with
  | inl w => rw [hz] at ha; simp at ha
  | inr r => rw [sumStep_iterate_inr]; rfl

private lemma shallow_tree_atDepth_le {V : Type*} [Fintype V] [DecidableEq V]
    (r : ℕ) (hr1 : 1 ≤ r) (_hrm : r ≤ Fintype.card V) :
    (Finset.univ.filter (fun px : (V → V ⊕ Unit) × V =>
      isSumForest px.1 ∧
      ∃ hx : ∃ t : ℕ, ((sumStep px.1)^[t] (Sum.inl px.2)).isRight = true,
        Nat.find hx = r)).card ≤
      (Fintype.card V).descFactorial r * abelTerm (Fintype.card V - r) (r + 1) := by
  set m := Fintype.card V
  let AtDepth : Finset ((V → V ⊕ Unit) × V) :=
    Finset.univ.filter (fun px =>
      isSumForest px.1 ∧
      ∃ hx : ∃ t : ℕ, ((sumStep px.1)^[t] (Sum.inl px.2)).isRight = true,
        Nat.find hx = r)
  let Target := Σ (v : Fin r ↪ V),
    {q : ↥(Finset.univ \ Finset.univ.image v) →
        ↥(Finset.univ \ Finset.univ.image v) ⊕ (↥(Finset.univ.image v) ⊕ Unit) // isSumForest q}
  have hstep_left : ∀ (p : V → V ⊕ Unit) (x : V)
      (hx : ∃ t : ℕ, ((sumStep p)^[t] (Sum.inl x)).isRight = true)
      (i : ℕ) (hi : i < Nat.find hx),
      ∃ y : V, (sumStep p)^[i] (Sum.inl x) = Sum.inl y := by
    intro p x hx i hi
    have hnot : ((sumStep p)^[i] (Sum.inl x)).isRight ≠ true := Nat.find_min hx hi
    cases hz : (sumStep p)^[i] (Sum.inl x) with
    | inl y => exact ⟨y, rfl⟩
    | inr u => rw [hz] at hnot; exact absurd rfl hnot
  have hpath_inj : ∀ (p : V → V ⊕ Unit) (x : V)
      (hx : ∃ t : ℕ, ((sumStep p)^[t] (Sum.inl x)).isRight = true)
      (i j : ℕ) (hi : i < Nat.find hx) (hj : j < Nat.find hx)
      (heq : (sumStep p)^[i] (Sum.inl x) = (sumStep p)^[j] (Sum.inl x)), i = j := by
    intro p x hx i j hi hj heq
    by_contra hne
    have haux : ∀ a b : ℕ, a < b → b < Nat.find hx →
        (sumStep p)^[a] (Sum.inl x) = (sumStep p)^[b] (Sum.inl x) → False := by
      intro a b hab hbn hfab
      have hstay : ∀ t : ℕ, a ≤ t → ∃ c : ℕ, a ≤ c ∧ c < b ∧
          (sumStep p)^[t] (Sum.inl x) = (sumStep p)^[c] (Sum.inl x) := by
        intro t
        induction t using Nat.strong_induction_on with
        | _ t ih =>
          intro hat
          by_cases htb : t < b
          · exact ⟨t, hat, htb, rfl⟩
          · have hlt : t - b + a < t := by omega
            obtain ⟨c, hac, hcb, hc⟩ := ih (t - b + a) hlt (by omega)
            refine ⟨c, hac, hcb, ?_⟩
            have hsplit : t = (t - b) + b := by omega
            conv_lhs => rw [hsplit]
            rw [Function.iterate_add_apply, ← hfab, ← Function.iterate_add_apply]
            exact hc
      obtain ⟨c, _, hcb, hc⟩ := hstay (Nat.find hx) (by omega)
      have hspec := Nat.find_spec hx
      rw [hc] at hspec
      exact Nat.find_min hx (lt_trans hcb hbn) hspec
    rcases lt_or_gt_of_ne hne with h | h
    · exact haux i j h hj heq
    · exact haux j i h hi heq.symm
  let toTarget : ↥AtDepth → Target := fun ⟨⟨p, x⟩, hpx⟩ =>
    have hp : isSumForest p := (Finset.mem_filter.mp hpx).2.1
    have hx : ∃ t : ℕ, ((sumStep p)^[t] (Sum.inl x)).isRight = true := hp x
    have hr_eq : Nat.find hx = r := (Finset.mem_filter.mp hpx).2.2.choose_spec
    let vfun : Fin r → V := fun i => Classical.choose (hstep_left p x hx i.val (by omega))
    have hv_spec : ∀ i : Fin r, (sumStep p)^[i.val] (Sum.inl x) = Sum.inl (vfun i) :=
      fun i => Classical.choose_spec (hstep_left p x hx i.val (by omega))
    have hv_inj : Function.Injective vfun := by
      intro i j hij
      have heq : (sumStep p)^[i.val] (Sum.inl x) = (sumStep p)^[j.val] (Sum.inl x) := by
        rw [hv_spec i, hv_spec j, hij]
      exact Fin.ext (hpath_inj p x hx i.val j.val (by omega) (by omega) heq)
    let v : Fin r ↪ V := ⟨vfun, hv_inj⟩
    let P : Finset V := Finset.univ.image v
    let V' : Finset V := Finset.univ \ P
    let q : ↥V' → ↥V' ⊕ (↥P ⊕ Unit) := fun w =>
      match p w.1 with
      | Sum.inr u => Sum.inr (Sum.inr u)
      | Sum.inl y =>
        if hy : y ∈ P then Sum.inr (Sum.inl ⟨y, hy⟩)
        else Sum.inl ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩
    have hq_forest : isSumForest q := by
      intro w
      have hw := hp w.1
      let t0 := Nat.find hw
      have ht0 : ((sumStep p)^[t0] (Sum.inl w.1)).isRight = true := Nat.find_spec hw
      by_cases hhit : ∃ t ≤ t0, ((sumStep q)^[t] (Sum.inl w)).isRight = true
      · obtain ⟨t, _, ht⟩ := hhit; exact ⟨t, ht⟩
      · exfalso
        push Not at hhit
        have hsim : ∀ t ≤ t0, ∃ y : ↥V', (sumStep q)^[t] (Sum.inl w) = Sum.inl y ∧
            (sumStep p)^[t] (Sum.inl w.1) = Sum.inl y.1 := by
          intro t
          induction t with
          | zero => intro _; exact ⟨w, rfl, rfl⟩
          | succ t ih =>
            intro ht
            obtain ⟨y, hqy, hpy⟩ := ih (by omega)
            have hnot : ((sumStep q)^[t + 1] (Sum.inl w)).isRight = false :=
              Bool.eq_false_iff.mpr (hhit (t + 1) ht)
            rw [Function.iterate_succ_apply', hqy] at hnot ⊢
            rw [Function.iterate_succ_apply', hpy]
            change (q y).isRight = false at hnot
            change ∃ z : ↥V', q y = Sum.inl z ∧ p y.1 = Sum.inl z.1
            cases hpy' : p y.1 with
            | inr u =>
              simp [q, hpy'] at hnot
            | inl z =>
              by_cases hz : z ∈ P
              · simp [q, hpy', hz] at hnot
              · refine ⟨⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩⟩, ?_, rfl⟩
                simp [q, hpy', hz]
        obtain ⟨y, _, hpy⟩ := hsim t0 le_rfl
        rw [hpy] at ht0
        simp at ht0
    ⟨v, ⟨q, hq_forest⟩⟩
  have htoTarget_inj : Function.Injective toTarget := by
    intro ⟨⟨p₁, x₁⟩, h₁⟩ ⟨⟨p₂, x₂⟩, h₂⟩ heq
    have hp₁ : isSumForest p₁ := (Finset.mem_filter.mp h₁).2.1
    have hp₂ : isSumForest p₂ := (Finset.mem_filter.mp h₂).2.1
    have hr₁ : Nat.find (hp₁ x₁) = r := (Finset.mem_filter.mp h₁).2.2.choose_spec
    have hr₂ : Nat.find (hp₂ x₂) = r := (Finset.mem_filter.mp h₂).2.2.choose_spec
    have hv_eq : (toTarget ⟨⟨p₁, x₁⟩, h₁⟩).1 = (toTarget ⟨⟨p₂, x₂⟩, h₂⟩).1 :=
      congrArg Sigma.fst heq
    let v₁ := (toTarget ⟨⟨p₁, x₁⟩, h₁⟩).1
    let v₂ := (toTarget ⟨⟨p₂, x₂⟩, h₂⟩).1
    have hv₁_spec : ∀ i : Fin r, (sumStep p₁)^[i.val] (Sum.inl x₁) = Sum.inl (v₁ i) :=
      fun i => Classical.choose_spec (hstep_left p₁ x₁ (hp₁ x₁) i.val (by omega))
    have hv₂_spec : ∀ i : Fin r, (sumStep p₂)^[i.val] (Sum.inl x₂) = Sum.inl (v₂ i) :=
      fun i => Classical.choose_spec (hstep_left p₂ x₂ (hp₂ x₂) i.val (by omega))
    have hx_eq : x₁ = x₂ := by
      have h1 : Sum.inl x₁ = Sum.inl (v₁ ⟨0, by omega⟩) := hv₁_spec ⟨0, by omega⟩
      have h2 : Sum.inl x₂ = Sum.inl (v₂ ⟨0, by omega⟩) := hv₂_spec ⟨0, by omega⟩
      have hv0 : v₁ ⟨0, by omega⟩ = v₂ ⟨0, by omega⟩ := congrFun (congrArg DFunLike.coe hv_eq) ⟨0, by omega⟩
      exact Sum.inl.inj (h1.trans ((congrArg Sum.inl hv0).trans h2.symm))
    have hp_eq : p₁ = p₂ := by
      funext z
      by_cases hz : z ∈ Finset.univ.image v₁
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
        have hv_i : v₁ i = v₂ i := congrFun (congrArg DFunLike.coe hv_eq) i
        by_cases hi : i.val + 1 < r
        · have h1 : p₁ (v₁ i) = Sum.inl (v₁ ⟨i.val + 1, hi⟩) := by
            have hs := hv₁_spec ⟨i.val + 1, hi⟩
            rw [Function.iterate_succ_apply', hv₁_spec i] at hs
            exact hs
          have h2 : p₂ (v₂ i) = Sum.inl (v₂ ⟨i.val + 1, hi⟩) := by
            have hs := hv₂_spec ⟨i.val + 1, hi⟩
            rw [Function.iterate_succ_apply', hv₂_spec i] at hs
            exact hs
          have hv_next : v₁ ⟨i.val + 1, hi⟩ = v₂ ⟨i.val + 1, hi⟩ :=
            congrFun (congrArg DFunLike.coe hv_eq) ⟨i.val + 1, hi⟩
          rw [h1, hv_i, h2, hv_next]
        · have hi_last : i.val + 1 = r := by omega
          have h1 : (p₁ (v₁ i)).isRight = true := by
            have hsp := Nat.find_spec (hp₁ x₁)
            rw [hr₁, ← hi_last, Function.iterate_succ_apply', hv₁_spec i] at hsp
            exact hsp
          have h2 : (p₂ (v₂ i)).isRight = true := by
            have hsp := Nat.find_spec (hp₂ x₂)
            rw [hr₂, ← hi_last, Function.iterate_succ_apply', hv₂_spec i] at hsp
            exact hsp
          rw [← hv_i] at h2
          cases hp1 : p₁ (v₁ i) with
          | inl _ => rw [hp1] at h1; simp at h1
          | inr u1 =>
            cases hp2 : p₂ (v₁ i) with
            | inl _ => rw [hp2] at h2; simp at h2
            | inr u2 => cases u1; cases u2; rfl
      · have hv12 : v₁ = v₂ := hv_eq
        have hz₂ : z ∉ Finset.univ.image v₂ := by rwa [← hv12]
        let decode {v : Fin r ↪ V}
            (val : ↥(Finset.univ \ Finset.univ.image v) ⊕ (↥(Finset.univ.image v) ⊕ Unit)) : V ⊕ Unit :=
          match val with
          | Sum.inl y => Sum.inl y.1
          | Sum.inr (Sum.inl y) => Sum.inl y.1
          | Sum.inr (Sum.inr u) => Sum.inr u
        have hdec : ∀ (p : V → V ⊕ Unit) (x : V) (hpx : (p, x) ∈ AtDepth)
            (hz' : z ∉ Finset.univ.image (toTarget ⟨⟨p, x⟩, hpx⟩).1),
            decode ((toTarget ⟨⟨p, x⟩, hpx⟩).2.1 ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz'⟩⟩) = p z := by
          intro p x hpx hz'
          dsimp only [toTarget, decode]
          cases hpz : p z with
          | inr u => rfl
          | inl y =>
            by_cases hy : y ∈ Finset.univ.image (toTarget ⟨⟨p, x⟩, hpx⟩).1
            · simp only [toTarget] at hy; simp only [hy, ↓reduceDIte]
            · simp only [toTarget] at hy; simp only [hy, ↓reduceDIte]
        have hq_val : decode ((toTarget ⟨⟨p₁, x₁⟩, h₁⟩).2.1 ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩⟩) =
            decode ((toTarget ⟨⟨p₂, x₂⟩, h₂⟩).2.1 ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz₂⟩⟩) := by
          have hfun : ∀ (a b : Target), a = b →
              ∀ (ha : z ∉ Finset.univ.image a.1) (hb : z ∉ Finset.univ.image b.1),
                decode (a.2.1 ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, ha⟩⟩) =
                decode (b.2.1 ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hb⟩⟩) := by
            rintro a _ rfl _ _; rfl
          exact hfun _ _ heq hz hz₂
        rw [← hdec p₁ x₁ h₁ hz, ← hdec p₂ x₂ h₂ hz₂, hq_val]
    exact Subtype.ext (Prod.ext hp_eq hx_eq)
  have hle := Fintype.card_le_of_injective toTarget htoTarget_inj
  rw [Fintype.card_coe, Fintype.card_sigma] at hle
  refine le_trans hle ?_
  have hfib : ∀ v : Fin r ↪ V,
      Fintype.card {q : ↥(Finset.univ \ Finset.univ.image v) →
        ↥(Finset.univ \ Finset.univ.image v) ⊕ (↥(Finset.univ.image v) ⊕ Unit) // isSumForest q} =
      abelTerm (m - r) (r + 1) := by
    intro v
    rw [Fintype.card_subtype]
    have hPcard : (Finset.univ.image v).card = r := by
      rw [Finset.card_image_of_injective _ v.injective, Finset.card_univ, Fintype.card_fin]
    have hV'card : (Finset.univ \ Finset.univ.image v).card = m - r := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hPcard]
    refine (card_isSumForest_eq_of_card_eq (V₂ := Fin (m - r)) (R₂ := Fin (r + 1)) ?_ ?_).trans
      (card_isSumForest_eq_abelTerm (m - r) (r + 1))
    · rw [Fintype.card_coe, hV'card, Fintype.card_fin]
    · rw [Fintype.card_sum, Fintype.card_coe, hPcard, Fintype.card_unit, Fintype.card_fin]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_embedding_eq,
    Fintype.card_fin]
  exact le_rfl

/-- At least half of all rooted Cayley trees on `|V| + 1` vertices have at least `(|V| + 1) / 2`
vertices within distance `h = ⌊3 √(|V| + 1)⌋` of the root. -/
lemma shallow_tree_markov_half {V : Type*} [Fintype V] [DecidableEq V] :
    let k := Fintype.card V + 1
    let h := Nat.floor (3 * Real.sqrt (k : ℝ))
    ((Finset.univ.filter (isSumForest (V := V) (R := Unit))).card : ℝ) / 2 ≤
      ((Finset.univ.filter (isShallowForest (V := V) h)).card : ℝ) := by
  intro k h
  set m := Fintype.card V
  have hk_eq : k = m + 1 := rfl
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let Forests := Finset.univ.filter (isSumForest (V := V) (R := Unit))
  have hFcard : Forests.card = k ^ (k - 2) := by
    have h1 := (card_isSumForest_eq_of_card_eq (V₁ := V) (R₁ := Unit) (V₂ := Fin m) (R₂ := Fin 1)
      (by simp [m]) (by simp)).trans (card_isSumForest_eq_abelTerm m 1)
    have h2 : abelTerm m 1 = k ^ (k - 2) := by
      have := abelTerm_one_eq k (by omega)
      simpa [show k - 1 = m by omega] using this
    exact h1.trans h2
  let deepCard (p : V → V ⊕ Unit) : ℕ :=
    (Finset.univ.filter (fun x : V => ((sumStep p)^[h] (Sum.inl x)).isRight = false)).card
  -- Exact telescoping profile `a r = ∏_{j=1}^r (k - j) / k`.
  let a (r : ℕ) : ℝ := ∏ j ∈ Finset.Icc 1 r, (((k - j : ℕ) : ℝ) / (k : ℝ))
  have ha_step : ∀ r : ℕ, 1 ≤ r → r ≤ m →
      (((m.descFactorial r : ℕ) : ℝ) * (abelTerm (m - r) (r + 1) : ℝ)) / (k : ℝ) ^ (k - 1) =
        a r - a (r + 1) := by
    intro r hr1 hrm
    have hdesc_eq : (m.descFactorial r : ℝ) = ∏ j ∈ Finset.Icc 1 r, ((k - j : ℕ) : ℝ) := by
      have hnat : m.descFactorial r = ∏ j ∈ Finset.Icc 1 r, (k - j) := by
        rw [Nat.descFactorial_eq_prod_range]
        refine Finset.prod_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
        · intro i hi; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩
        · intro x _ y _ hxy; omega
        · intro j hj; have hj' := Finset.mem_Icc.mp hj
          exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i _; rw [hk_eq]; omega
      exact_mod_cast hnat
    have ha_rew : a r = (∏ j ∈ Finset.Icc 1 r, ((k - j : ℕ) : ℝ)) / (k : ℝ) ^ r := by
      dsimp only [a]
      rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    have ha_next : a (r + 1) = a r * (((k - (r + 1) : ℕ) : ℝ) / (k : ℝ)) := by
      dsimp only [a]
      have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), mul_comm]
    have hdiff : a r - a (r + 1) = a r * (((r + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      rw [ha_next]
      have h1 : (1 : ℝ) - ((k - (r + 1) : ℕ) : ℝ) / (k : ℝ) = ((r + 1 : ℕ) : ℝ) / (k : ℝ) := by
        rw [Nat.cast_sub (by omega)]; field_simp [hkpos.ne']; push_cast; ring
      calc a r - a r * (((k - (r + 1) : ℕ) : ℝ) / (k : ℝ))
          = a r * (1 - ((k - (r + 1) : ℕ) : ℝ) / (k : ℝ)) := by ring
        _ = a r * (((r + 1 : ℕ) : ℝ) / (k : ℝ)) := by rw [h1]
    rw [hdesc_eq, hdiff, ha_rew]
    by_cases hrm_eq : r = m
    · subst hrm_eq
      simp only [Nat.sub_self, abelTerm, ↓reduceIte, Nat.cast_one, mul_one]
      have hk1 : k - 1 = m := by omega
      have hkm : ((m + 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hk_eq.symm
      rw [hk1, hkm, div_self hkpos.ne', mul_one]
    · have hmr_ne : m - r ≠ 0 := by omega
      unfold abelTerm
      rw [ite_eq_right_iff.mpr (fun hc => absurd hc hmr_ne)]
      have hsum_k : r + 1 + (m - r) = k := by omega
      rw [hsum_k]
      push_cast
      have hpow : (k : ℝ) ^ (k - 1) = (k : ℝ) ^ r * (k : ℝ) * (k : ℝ) ^ (m - r - 1) := by
        rw [← pow_succ, ← pow_add]; congr 1; omega
      rw [hpow]
      have hne1 : (k : ℝ) ^ r ≠ 0 := by positivity
      have hne2 : (k : ℝ) ^ (m - r - 1) ≠ 0 := by positivity
      field_simp [hkpos.ne', hne1, hne2]
  -- Count pairs `(p, x)` at exact distance `r` (`1 ≤ r ≤ m`).
  let AtDepth (r : ℕ) : Finset ((V → V ⊕ Unit) × V) :=
    Finset.univ.filter (fun px =>
      isSumForest px.1 ∧
      ∃ hx : ∃ t : ℕ, ((sumStep px.1)^[t] (Sum.inl px.2)).isRight = true,
        Nat.find hx = r)
  have hAtDepth_le : ∀ r : ℕ, 1 ≤ r → r ≤ m →
      (AtDepth r).card ≤ m.descFactorial r * abelTerm (m - r) (r + 1) :=
    fun r hr1 hrm => shallow_tree_atDepth_le r hr1 hrm
  -- Total deep pairs `(p, x)` is bounded by `∑_{r = h + 1}^m (AtDepth r).card`.
  let DeepPairs := Finset.univ.filter (fun px : (V → V ⊕ Unit) × V =>
    isSumForest px.1 ∧ ((sumStep px.1)^[h] (Sum.inl px.2)).isRight = false)
  have hDeep_sum : (∑ p ∈ Forests, (deepCard p : ℝ)) = (DeepPairs.card : ℝ) := by
    have hnat : ∑ p ∈ Forests, deepCard p = DeepPairs.card := by
      dsimp only [DeepPairs, Forests, deepCard]
      rw [Finset.card_filter]
      have hprod : (Finset.univ : Finset ((V → V ⊕ Unit) × V)) = Finset.univ ×ˢ Finset.univ :=
        Finset.univ_product_univ.symm
      rw [hprod, Finset.sum_product, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      by_cases hp : isSumForest p
      · rw [Finset.card_filter]; simp [hp]
      · simp [hp]
    exact_mod_cast hnat
  have hDeep_cov : DeepPairs ⊆ (Finset.Icc (h + 1) m).biUnion AtDepth := by
    intro ⟨p, x⟩ hpx
    obtain ⟨hp, hfalse⟩ := (Finset.mem_filter.mp hpx).2
    have hx : ∃ t : ℕ, ((sumStep p)^[t] (Sum.inl x)).isRight = true := hp x
    let r := Nat.find hx
    have hr_gt : h < r := by
      by_contra hle
      have htrue := sumStep_iterate_inr_stays p (Nat.find_spec hx) (Nat.not_lt.mp hle)
      rw [hfalse] at htrue; simp at htrue
    have hr_le : r ≤ m := by
      -- First `r` vertices are distinct elements of `V`.
      have hstep_l : ∀ i : Fin r, ∃ y : V, (sumStep p)^[i.val] (Sum.inl x) = Sum.inl y := by
        intro i
        have hnot : ((sumStep p)^[i.val] (Sum.inl x)).isRight ≠ true := Nat.find_min hx i.isLt
        cases hz : (sumStep p)^[i.val] (Sum.inl x) with
        | inl y => exact ⟨y, rfl⟩
        | inr _ => rw [hz] at hnot; exact absurd rfl hnot
      let f : Fin r → V := fun i => Classical.choose (hstep_l i)
      have hf_inj : Function.Injective f := by
        intro i j hij
        have heq : (sumStep p)^[i.val] (Sum.inl x) = (sumStep p)^[j.val] (Sum.inl x) := by
          rw [Classical.choose_spec (hstep_l i), Classical.choose_spec (hstep_l j)]
          exact congrArg Sum.inl hij
        by_contra hne
        have haux : ∀ a b : ℕ, a < b → b < r →
            (sumStep p)^[a] (Sum.inl x) = (sumStep p)^[b] (Sum.inl x) → False := by
          intro a b hab hbr hfab
          have hstay : ∀ t : ℕ, a ≤ t → ∃ c : ℕ, a ≤ c ∧ c < b ∧
              (sumStep p)^[t] (Sum.inl x) = (sumStep p)^[c] (Sum.inl x) := by
            intro t
            induction t using Nat.strong_induction_on with
            | _ t ih =>
              intro hat
              by_cases htb : t < b
              · exact ⟨t, hat, htb, rfl⟩
              · obtain ⟨c, hac, hcb, hc⟩ := ih (t - b + a) (by omega) (by omega)
                refine ⟨c, hac, hcb, ?_⟩
                conv_lhs => rw [show t = (t - b) + b by omega]
                rw [Function.iterate_add_apply, ← hfab, ← Function.iterate_add_apply]
                exact hc
          obtain ⟨c, _, hcb, hc⟩ := hstay r (by omega)
          have hsp := Nat.find_spec hx
          rw [hc] at hsp
          exact Nat.find_min hx (lt_trans hcb hbr) hsp
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h1
        · exact haux i.val j.val h1 j.isLt heq
        · exact haux j.val i.val h1 i.isLt heq.symm
      have hcard := Fintype.card_le_of_injective f hf_inj
      rwa [Fintype.card_fin] at hcard
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨by omega, hr_le⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hx, rfl⟩⟩
  -- Average deep fraction `≤ 1 / 4`.
  have havg_le : (DeepPairs.card : ℝ) / (k : ℝ) ^ (k - 1) ≤ 1 / 4 := by
    have hle1 : (DeepPairs.card : ℝ) ≤ ∑ r ∈ Finset.Icc (h + 1) m, ((AtDepth r).card : ℝ) := by
      have hnat : DeepPairs.card ≤ ∑ r ∈ Finset.Icc (h + 1) m, (AtDepth r).card :=
        le_trans (Finset.card_le_card hDeep_cov) Finset.card_biUnion_le
      exact_mod_cast hnat
    refine le_trans (div_le_div_of_nonneg_right hle1 (by positivity)) ?_
    rw [Finset.sum_div]
    have hsum_tele : ∑ r ∈ Finset.Icc (h + 1) m, ((AtDepth r).card : ℝ) / (k : ℝ) ^ (k - 1) ≤
        if h + 1 ≤ m then a (h + 1) else 0 := by
      by_cases hhm : h + 1 ≤ m
      · rw [ite_eq_left_iff.mpr (fun hc => absurd hhm hc)]
        have hstep : ∑ r ∈ Finset.Icc (h + 1) m, ((AtDepth r).card : ℝ) / (k : ℝ) ^ (k - 1) ≤
            ∑ r ∈ Finset.Icc (h + 1) m, (a r - a (r + 1)) := by
          refine Finset.sum_le_sum (fun r hr => ?_)
          have hr' := Finset.mem_Icc.mp hr
          rw [← ha_step r (by omega) hr'.2]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hAtDepth_le r (by omega) hr'.2) (by positivity)
        refine le_trans hstep ?_
        have htele : ∑ r ∈ Finset.Icc (h + 1) m, (a r - a (r + 1)) = a (h + 1) - a (m + 1) := by
          have hbij : ∑ r ∈ Finset.Icc (h + 1) m, (a r - a (r + 1)) =
              ∑ i ∈ Finset.range (m - h), (a (h + 1 + i) - a (h + 1 + i + 1)) := by
            refine Finset.sum_bij (fun r _ => r - (h + 1)) ?_ ?_ ?_ ?_
            · intro r hr; have hr' := Finset.mem_Icc.mp hr; exact Finset.mem_range.mpr (by omega)
            · intro x hx y hy hxy
              have hx' := Finset.mem_Icc.mp hx; have hy' := Finset.mem_Icc.mp hy; omega
            · intro i hi; have hi' := Finset.mem_range.mp hi
              exact ⟨h + 1 + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro r hr; have hr' := Finset.mem_Icc.mp hr
              have h1 : h + 1 + (r - (h + 1)) = r := by omega
              rw [h1]
          rw [hbij]
          have hsum := Finset.sum_range_sub' (fun i => a (h + 1 + i)) (m - h)
          have h_end : h + 1 + (m - h) = m + 1 := by omega
          simpa [h_end, add_assoc] using hsum
        have ham1 : a (m + 1) = 0 := by
          dsimp only [a]
          refine Finset.prod_eq_zero (i := k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ?_
          simp
        linarith
      · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hhm)]
        have hemp : Finset.Icc (h + 1) m = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
    refine le_trans hsum_tele ?_
    split_ifs with hhm
    · -- Bound `a (h + 1) ≤ exp(-((h + 1)^2) / (2 k)) ≤ exp(-2) ≤ 1 / 4`.
      have hterm_exp : ∀ j ∈ Finset.Icc 1 (h + 1),
          ((k - j : ℕ) : ℝ) / (k : ℝ) ≤ Real.exp (-((j : ℝ) / (k : ℝ))) := by
        intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have hrew : ((k - j : ℕ) : ℝ) / (k : ℝ) = -((j : ℝ) / (k : ℝ)) + 1 := by
          rw [Nat.cast_sub (by omega)]; field_simp [hkpos.ne']; ring
        rw [hrew]
        exact Real.add_one_le_exp _
      have hprod_le_aux : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
          (∀ j ∈ s, 0 ≤ f j) → (∀ j ∈ s, f j ≤ g j) → ∏ j ∈ s, f j ≤ ∏ j ∈ s, g j := by
        intro s f g hf hfg
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hx ih =>
          rw [Finset.prod_insert hx, Finset.prod_insert hx]
          exact mul_le_mul (hfg x (Finset.mem_insert_self x s))
            (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
                (fun j hj => hfg j (Finset.mem_insert_of_mem hj)))
            (Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj))
            (le_trans (hf x (Finset.mem_insert_self x s)) (hfg x (Finset.mem_insert_self x s)))
      have hprod_exp : a (h + 1) ≤ Real.exp (-(∑ j ∈ Finset.Icc 1 (h + 1), (j : ℝ)) / (k : ℝ)) := by
        dsimp only [a]
        calc ∏ j ∈ Finset.Icc 1 (h + 1), ((k - j : ℕ) : ℝ) / (k : ℝ)
            ≤ ∏ j ∈ Finset.Icc 1 (h + 1), Real.exp (-((j : ℝ) / (k : ℝ))) :=
              hprod_le_aux _ _ _ (fun _ _ => by positivity) hterm_exp
          _ = Real.exp (∑ j ∈ Finset.Icc 1 (h + 1), -((j : ℝ) / (k : ℝ))) := (Real.exp_sum _ _).symm
          _ = Real.exp (-(∑ j ∈ Finset.Icc 1 (h + 1), (j : ℝ)) / (k : ℝ)) := by
              congr 1; rw [Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]
      have htri : ((h + 1 : ℕ) : ℝ) ^ 2 / 2 ≤ ∑ j ∈ Finset.Icc 1 (h + 1), (j : ℝ) := by
        have hnat : ∀ n : ℕ, n * (n + 1) = 2 * ∑ j ∈ Finset.Icc 1 n, j := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp)]
            linarith
        have hreal0 : (((h + 1) * (h + 2) : ℕ) : ℝ) = ((2 * ∑ j ∈ Finset.Icc 1 (h + 1), j : ℕ) : ℝ) := by
          exact_mod_cast hnat (h + 1)
        have hreal : ((h + 1 : ℕ) : ℝ) * ((h + 2 : ℕ) : ℝ) = 2 * ∑ j ∈ Finset.Icc 1 (h + 1), (j : ℝ) := by
          simpa [Nat.cast_mul, Nat.cast_sum] using hreal0
        have hle : ((h + 1 : ℕ) : ℝ) ≤ ((h + 2 : ℕ) : ℝ) := by exact_mod_cast (show h + 1 ≤ h + 2 by omega)
        nlinarith [show (0 : ℝ) ≤ ((h + 1 : ℕ) : ℝ) by positivity]
      have hh_gt : 3 * Real.sqrt (k : ℝ) < ((h + 1 : ℕ) : ℝ) := by
        dsimp only [h]; push_cast; exact Nat.lt_floor_add_one _
      have hh_sq : 9 * (k : ℝ) < ((h + 1 : ℕ) : ℝ) ^ 2 := by
        have hsq := pow_lt_pow_left₀ hh_gt (by positivity) (show 2 ≠ 0 by norm_num)
        have h9 : (3 * Real.sqrt (k : ℝ)) ^ 2 = 9 * (k : ℝ) := by
          rw [mul_pow, Real.sq_sqrt hkpos.le]; ring
        linarith
      have hexp_arg : -(∑ j ∈ Finset.Icc 1 (h + 1), (j : ℝ)) / (k : ℝ) ≤ -2 := by
        rw [div_le_iff₀ hkpos]; linarith
      have hexp_m2 : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
        rw [Real.exp_neg, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num,
          inv_le_inv₀ (Real.exp_pos 2) (by norm_num)]
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h2 : Real.exp (2 : ℝ) = Real.exp 1 ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h2]; nlinarith
      exact le_trans hprod_exp (le_trans (Real.exp_le_exp.mpr hexp_arg) hexp_m2)
    · norm_num
  -- Markov's inequality on `Forests`.
  have hdeep_total : ∑ p ∈ Forests, (deepCard p : ℝ) ≤ (1 / 4 : ℝ) * (k : ℝ) * (Forests.card : ℝ) := by
    rw [hDeep_sum, hFcard, Nat.cast_pow]
    have hmul := (div_le_iff₀ (show (0 : ℝ) < (k : ℝ) ^ (k - 1) by positivity)).mp havg_le
    have hpow : (k : ℝ) ^ (k - 1) = (k : ℝ) * (k : ℝ) ^ (k - 2) := by
      by_cases hk1 : k = 1
      · rw [hk1]; simp
      · rw [← pow_succ']; congr 1; omega
    rw [hpow] at hmul
    linarith
  let Bad := Forests.filter (fun p => (k : ℝ) / 2 < (deepCard p : ℝ))
  let Good := Finset.univ.filter (isShallowForest (V := V) h)
  have hBad_card : (Bad.card : ℝ) ≤ (Forests.card : ℝ) / 2 := by
    have h1 : ((k : ℝ) / 2) * (Bad.card : ℝ) ≤ ∑ p ∈ Bad, (deepCard p : ℝ) := by
      calc ((k : ℝ) / 2) * (Bad.card : ℝ)
          = ∑ _p ∈ Bad, ((k : ℝ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ p ∈ Bad, (deepCard p : ℝ) :=
            Finset.sum_le_sum (fun p hp => le_of_lt (Finset.mem_filter.mp hp).2)
    have h2 : ∑ p ∈ Bad, (deepCard p : ℝ) ≤ ∑ p ∈ Forests, (deepCard p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
    have h3 : ((k : ℝ) / 2) * (Bad.card : ℝ) ≤ (1 / 4 : ℝ) * (k : ℝ) * (Forests.card : ℝ) :=
      le_trans h1 (le_trans h2 hdeep_total)
    nlinarith
  have hpart : Forests.card = Good.card + Bad.card := by
    have hG_eq : Good = Forests.filter (fun p => ¬ ((k : ℝ) / 2 < (deepCard p : ℝ))) := by
      ext p
      simp only [Good, Forests, isShallowForest, deepCard, Finset.mem_filter, Finset.mem_univ,
        true_and, not_lt, hk_eq]
      rfl
    rw [hG_eq, add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := Forests)
      (fun p => (k : ℝ) / 2 < (deepCard p : ℝ))).symm
  have hpart_real : (Forests.card : ℝ) = (Good.card : ℝ) + (Bad.card : ℝ) := by exact_mod_cast hpart
  linarith

/-! ### Downstream walk survival probability on `R → U` -/

private lemma exp_neg_three_halves_le_quarter : Real.exp (-(3 / 2 : ℝ)) ≤ 1 / 4 := by
  rw [Real.exp_neg, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num,
    inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
  have he_gt : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow2 : Real.exp (3 / 2 : ℝ) ^ 2 = (Real.exp 1) ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
  have hgt16 : (4 : ℝ) ^ 2 < Real.exp (3 / 2 : ℝ) ^ 2 := by
    rw [hpow2]
    have h3 : (27 / 10 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
    linarith [show (4 : ℝ) ^ 2 < (27 / 10 : ℝ) ^ 3 by norm_num]
  exact (lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le hgt16).le

/-- Given disjoint `S₁, S₂ ⊆ nonDPSet N d` with `|S₁| + |S₂| ≤ N / 8`, let `R = nonDPSet \ (S₁ ∪ S₂)`
and `U = univ \ (S₁ ∪ S₂)`, and `L_y = (2 * N) / d`. At least half of all pairs `(q : ↥R → ↥U, y* : Fin N)`
satisfy `y* ∈ U` and hit `dpSet N d` within `L_y` steps under `q`. -/
lemma downstream_walk_good_prob {N d : ℕ}
    (hN2 : 2 ≤ N) (hd_lo : 8 * N ≤ d ^ 2) (hd_hi : 4 * d ≤ N)
    {S₁ S₂ : Finset (Fin N)} (hS₁ : S₁ ⊆ nonDPSet N d) (hS₂ : S₂ ⊆ nonDPSet N d)
    (hdisj : Disjoint S₁ S₂) (hsmall : S₁.card + S₂.card ≤ N / 8) :
    let R : Finset (Fin N) := nonDPSet N d \ (S₁ ∪ S₂)
    let U : Finset (Fin N) := Finset.univ \ (S₁ ∪ S₂)
    let L_y : ℕ := (2 * N) / d
    let GoodDown := Finset.univ.filter (fun p : (↥R → ↥U) × Fin N =>
      p.2 ∈ U ∧
      ∃ s : ℕ, s ≤ L_y ∧
        (∀ i < s, ∃ _ : ((extMap (fun x : ↥R => (p.1 x).1))^[i] p.2) ∈ R,
          d ≤ ((extMap (fun x : ↥R => (p.1 x).1))^[i] p.2).val) ∧
        ((extMap (fun x : ↥R => (p.1 x).1))^[s] p.2).val < d)
    (1 / 2 : ℝ) * (((U.card : ℝ) ^ R.card) * (N : ℝ)) ≤ (GoodDown.card : ℝ) := by
  intro R U L_y GoodDown
  have hd1 : 1 ≤ d := by nlinarith
  have hd32 : 32 ≤ d := by nlinarith
  have hN128 : 128 ≤ N := by omega
  have hdN : d ≤ N := by omega
  have hLy1 : 1 ≤ L_y := by
    dsimp only [L_y]; exact Nat.div_pos (by omega) (by omega)
  set K := S₁.card + S₂.card
  set N' := N - K
  have hU_card : U.card = N' := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisj]
  have hR_card : R.card = N' - d := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset hS₁ hS₂), card_nonDPSet hdN,
      Finset.card_union_of_disjoint hdisj]
    omega
  have hdN' : d ≤ N' := by omega
  have hN'1 : 1 ≤ N' := by omega
  have hDsubU : dpSet N d ⊆ U := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxU => ?_⟩
    have hxd : x.val < d := (Finset.mem_filter.mp hx).2
    have hndp : x ∈ nonDPSet N d := by
      rcases Finset.mem_union.mp hxU with h1 | h2
      · exact hS₁ h1
      · exact hS₂ h2
    have := (Finset.mem_filter.mp hndp).2
    omega
  -- Construct bijection `eU : ↥U ≃ Fin N'` preserving `< d` (fixing `dpSet N d` pointwise).
  let eR : ↥R ≃ Fin (N' - d) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hR_card])
  have hU_split : ∀ x : ↥U, d ≤ x.1.val → x.1 ∈ R := by
    intro ⟨x, hxU⟩ hdx
    have hxnot : x ∉ S₁ ∪ S₂ := (Finset.mem_sdiff.mp hxU).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hdx⟩, hxnot⟩
  let eU : ↥U ≃ Fin N' :=
    { toFun := fun x =>
        if h : x.1.val < d then ⟨x.1.val, by omega⟩
        else ⟨d + (eR ⟨x.1, hU_split x (Nat.not_lt.mp h)⟩).val, by omega⟩
      invFun := fun z =>
        if h : z.val < d then
          ⟨⟨z.val, by omega⟩, hDsubU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
        else
          let r := eR.symm ⟨z.val - d, by omega⟩
          ⟨r.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r.1, (Finset.mem_sdiff.mp r.2).2⟩⟩
      left_inv := fun ⟨x, hxU⟩ => by
        apply Subtype.ext
        by_cases hx : x.val < d
        · simp [hx]
        · have hge : ¬ (d + (eR ⟨x, hU_split ⟨x, hxU⟩ (Nat.not_lt.mp hx)⟩).val < d) := by omega
          simp only [hx, hge, ↓reduceDIte]
          have hsub : d + (eR ⟨x, hU_split ⟨x, hxU⟩ (Nat.not_lt.mp hx)⟩).val - d =
              (eR ⟨x, hU_split ⟨x, hxU⟩ (Nat.not_lt.mp hx)⟩).val := Nat.add_sub_cancel_left _ _
          have hfin : (⟨d + (eR ⟨x, hU_split ⟨x, hxU⟩ (Nat.not_lt.mp hx)⟩).val - d, by omega⟩ : Fin (N' - d)) =
              eR ⟨x, hU_split ⟨x, hxU⟩ (Nat.not_lt.mp hx)⟩ := Fin.ext hsub
          rw [hfin, eR.symm_apply_apply]
      right_inv := fun z => by
        apply Fin.ext
        by_cases hz : z.val < d
        · simp [hz]
        · simp only [hz, ↓reduceDIte]
          have hr_ndp : d ≤ (eR.symm ⟨z.val - d, by omega⟩).1.val :=
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp (eR.symm ⟨z.val - d, by omega⟩).2).1).2
          have hnotlt : ¬ ((eR.symm ⟨z.val - d, by omega⟩).1.val < d) := by omega
          simp only [hnotlt, ↓reduceDIte]
          have hsub_eq : (⟨(eR.symm ⟨z.val - d, by omega⟩).1,
              hU_split ⟨(eR.symm ⟨z.val - d, by omega⟩).1,
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp (eR.symm ⟨z.val - d, by omega⟩).2).2⟩⟩
                (Nat.not_lt.mp hnotlt)⟩ : ↥R) = eR.symm ⟨z.val - d, by omega⟩ :=
            Subtype.ext rfl
          rw [hsub_eq, eR.apply_symm_apply]
          dsimp; omega }
  have heU_dp : ∀ x : ↥U, (eU x).val < d ↔ x.1.val < d := by
    intro x
    by_cases hx : x.1.val < d
    · simp only [eU, Equiv.coe_fn_mk, hx, ↓reduceDIte]
    · simp only [eU, Equiv.coe_fn_mk, hx, ↓reduceDIte]
      exact ⟨fun h => by omega, False.elim⟩
  -- Equivalence `(Fin N' → Fin N') × Fin N' ≃ ((↥R → ↥U) × (Fin d → Fin N')) × ↥U`.
  let splitF : (Fin N' → Fin N') ≃ (↥R → ↥U) × (Fin d → Fin N') :=
    { toFun := fun f =>
        (fun x => eU.symm (f (eU ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp x.2).2⟩⟩)),
         fun i => f ⟨i.val, by omega⟩)
      invFun := fun ⟨q, hD⟩ z =>
        if hz : z.val < d then hD ⟨z.val, hz⟩
        else
          let u := eU.symm z
          have hdu : d ≤ u.1.val := by
            have := (heU_dp u).not.mp (by simpa [u] using hz)
            exact Nat.not_lt.mp this
          eU (q ⟨u.1, hU_split u hdu⟩)
      left_inv := fun f => by
        funext z
        by_cases hz : z.val < d
        · simp [hz]
        · simp only [hz, ↓reduceDIte]
          have hdu : d ≤ (eU.symm z).1.val :=
            Nat.not_lt.mp ((heU_dp (eU.symm z)).not.mp (by simpa using hz))
          have hEq : (⟨(eU.symm z).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
              (Finset.mem_sdiff.mp (hU_split (eU.symm z) hdu)).2⟩⟩ : ↥U) = eU.symm z := Subtype.ext rfl
          rw [hEq, eU.apply_symm_apply, eU.apply_symm_apply]
      right_inv := fun ⟨q, hD⟩ => by
        apply Prod.ext
        · funext ⟨x, hxR⟩
          have hdx : d ≤ x.val := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxR).1).2
          have hnotlt : ¬ ((eU ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hxR).2⟩⟩).val < d) := by
            rw [heU_dp]; dsimp only; omega
          simp only [hnotlt, ↓reduceDIte]
          have hback : eU.symm (eU ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hxR).2⟩⟩) =
              ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hxR).2⟩⟩ :=
            eU.symm_apply_apply _
          have hsub : (⟨(eU.symm (eU ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hxR).2⟩⟩)).1,
              hU_split _ (by rw [hback]; exact hdx)⟩ : ↥R) = ⟨x, hxR⟩ := Subtype.ext (by simp [hback])
          rw [hsub, eU.symm_apply_apply]
        · funext i
          simp [i.isLt] }
  -- Whenever `trailHitsDP d L_y f (eU y)` holds, `(q, y.1) ∈ GoodDown`.
  have hgood_of_hit : ∀ (f : Fin N' → Fin N') (y : ↥U),
      trailHitsDP d L_y f (eU y) → ((splitF f).1, y.1) ∈ GoodDown := by
    intro f y hhit
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2, ?_⟩
    by_cases hyd : y.1.val < d
    · exact ⟨0, Nat.zero_le L_y, fun _ hi => absurd hi (Nat.not_lt_zero _), hyd⟩
    · have hdy : d ≤ y.1.val := Nat.not_lt.mp hyd
      set s := trailLen d f L_y (eU y)
      have hs_le : s ≤ L_y := trailLen_le f (eU y)
      have hsim : ∀ i ≤ s, (extMap (fun x : ↥R => ((splitF f).1 x).1))^[i] y.1 =
          (eU.symm (f^[i] (eU y))).1 := by
        intro i
        induction i with
        | zero => intro _; simp
        | succ i ih =>
          intro hi
          have hprev := ih (by omega)
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hprev]
          have hnonDP : d ≤ (f^[i] (eU y)).val := by
            cases i with
            | zero =>
              simp only [Function.iterate_zero_apply]
              have := (heU_dp y).not.mpr hyd
              exact Nat.not_lt.mp this
            | succ i' => exact trailLen_mem_nonDP (L := L_y) (Nat.succ_pos i') (by omega)
          have hu_nonDP : d ≤ (eU.symm (f^[i] (eU y))).1.val := by
            have := (heU_dp (eU.symm (f^[i] (eU y)))).not.mp (by simpa using Nat.not_lt.mpr hnonDP)
            exact Nat.not_lt.mp this
          have huR : (eU.symm (f^[i] (eU y))).1 ∈ R := hU_split _ hu_nonDP
          simp only [extMap, huR, ↓reduceDIte, splitF, Equiv.coe_fn_mk]
          have hUeq : (⟨(eU.symm (f^[i] (eU y))).1,
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp huR).2⟩⟩ : ↥U) =
              eU.symm (f^[i] (eU y)) := Subtype.ext rfl
          rw [hUeq, eU.apply_symm_apply]
      refine ⟨s, hs_le, ?_, ?_⟩
      · intro i hi
        rw [hsim i (by omega)]
        have hnonDP : d ≤ (f^[i] (eU y)).val := by
          cases i with
          | zero =>
            simp only [Function.iterate_zero_apply]
            have := (heU_dp y).not.mpr hyd
            exact Nat.not_lt.mp this
          | succ i' => exact trailLen_mem_nonDP (L := L_y) (Nat.succ_pos i') hi
        have hu_nonDP : d ≤ (eU.symm (f^[i] (eU y))).1.val := by
          have := (heU_dp (eU.symm (f^[i] (eU y)))).not.mp (by simpa using Nat.not_lt.mpr hnonDP)
          exact Nat.not_lt.mp this
        exact ⟨hU_split _ hu_nonDP, hu_nonDP⟩
      · rw [hsim s le_rfl]
        exact (heU_dp (eU.symm (f^[s] (eU y)))).mp (by simpa using hhit.2)
  -- Relate `GoodDown.card` to `unifProb (trailHitsDP d L_y)` on `Fin N'`.
  let HitN' := Finset.univ.filter (fun p : (Fin N' → Fin N') × Fin N' => trailHitsDP d L_y p.1 p.2)
  have hHit_le : HitN'.card ≤ GoodDown.card * N' ^ d := by
    let mapTo : ↥HitN' → ↥GoodDown × (Fin d → Fin N') := fun ⟨⟨f, z⟩, hf⟩ =>
      (⟨((splitF f).1, (eU.symm z).1),
        hgood_of_hit f (eU.symm z) (by simpa using (Finset.mem_filter.mp hf).2)⟩,
       (splitF f).2)
    have hmap_inj : Function.Injective mapTo := by
      intro ⟨⟨f₁, z₁⟩, _⟩ ⟨⟨f₂, z₂⟩, _⟩ heq
      dsimp only [mapTo] at heq
      have h1 : (splitF f₁).1 = (splitF f₂).1 := congrArg (fun x => x.1.1.1) heq
      have h2 : (splitF f₁).2 = (splitF f₂).2 := (Prod.mk.inj heq).2
      have hy : (eU.symm z₁).1 = (eU.symm z₂).1 := congrArg (fun x => x.1.1.2) heq
      have hf : f₁ = f₂ := splitF.injective (Prod.ext h1 h2)
      have hz : z₁ = z₂ := eU.symm.injective (Subtype.ext hy)
      exact Subtype.ext (Prod.ext hf hz)
    have hle := Fintype.card_le_of_injective mapTo hmap_inj
    rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin] at hle
    exact hle
  -- Lower bound `HitN'.card / (N'^(N' + 1)) ≥ 5 / 8` from M2 Theorem 4(1) + Theorem 3(2).
  have hfail_le : unifProb (fun p : (Fin N' → Fin N') × Fin N' => ¬ trailHitsDP d L_y p.1 p.2) ≤ 3 / 8 := by
    have hsand := (trail_failure_sandwich_and_expect_le N' d L_y hd1 hdN' hLy1).2.1
    have htrap := pTrapFormula_le_div_sq N' d hd1 hdN'
    have htrap_le : (N' : ℝ) / (d : ℝ) ^ 2 ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hN'le : N' ≤ N := by omega
      have : N' * 8 ≤ 1 * d ^ 2 := by nlinarith
      exact_mod_cast this
    have hpow_le : (1 - (d : ℝ) / (N' : ℝ)) ^ L_y ≤ 1 / 4 := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hN'pos : (0 : ℝ) < (N' : ℝ) := by positivity
      have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
      have h1 : 1 - (d : ℝ) / (N' : ℝ) ≤ 1 - (d : ℝ) / (N : ℝ) := by
        have : (d : ℝ) / (N : ℝ) ≤ (d : ℝ) / (N' : ℝ) :=
          div_le_div_of_nonneg_left hdpos.le hN'pos (by exact_mod_cast (show N' ≤ N by omega))
        linarith
      have h0 : 0 ≤ 1 - (d : ℝ) / (N' : ℝ) := by
        rw [sub_nonneg, div_le_one hN'pos]; exact_mod_cast hdN'
      have h2 : 1 - (d : ℝ) / (N : ℝ) ≤ Real.exp (-((d : ℝ) / (N : ℝ))) := by
        have := Real.add_one_le_exp (-((d : ℝ) / (N : ℝ))); linarith
      have h3 : (1 - (d : ℝ) / (N' : ℝ)) ^ L_y ≤ Real.exp (-((d : ℝ) / (N : ℝ)) * (L_y : ℝ)) := by
        calc (1 - (d : ℝ) / (N' : ℝ)) ^ L_y
            ≤ (1 - (d : ℝ) / (N : ℝ)) ^ L_y := pow_le_pow_left₀ h0 h1 L_y
          _ ≤ (Real.exp (-((d : ℝ) / (N : ℝ)))) ^ L_y :=
              pow_le_pow_left₀ (le_trans h0 h1) h2 L_y
          _ = Real.exp (-((d : ℝ) / (N : ℝ)) * (L_y : ℝ)) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
      have harg : -((d : ℝ) / (N : ℝ)) * (L_y : ℝ) ≤ -(3 / 2 : ℝ) := by
        have hdiv : 2 * N - d ≤ d * L_y := by
          have := Nat.div_add_mod (2 * N) d
          have hmod := Nat.mod_lt (2 * N) (show 0 < d by omega)
          dsimp only [L_y]; omega
        have h32 : 3 * N ≤ 2 * (d * L_y) := by omega
        have h32r : 3 * (N : ℝ) ≤ 2 * ((d : ℝ) * (L_y : ℝ)) := by exact_mod_cast h32
        have : (3 / 2 : ℝ) ≤ ((d : ℝ) / (N : ℝ)) * (L_y : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) hNpos]; linarith
        linarith
      exact le_trans h3 (le_trans (Real.exp_le_exp.mpr harg) exp_neg_three_halves_le_quarter)
    linarith
  have hHit_ge : (5 / 8 : ℝ) * ((N' : ℝ) ^ N' * (N' : ℝ)) ≤ (HitN'.card : ℝ) := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ((Fin N' → Fin N') × Fin N')))
      (fun p : (Fin N' → Fin N') × Fin N' => trailHitsDP d L_y p.1 p.2)
    have hcard_univ : (Finset.univ : Finset ((Fin N' → Fin N') × Fin N')).card = N' ^ N' * N' := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    have htot_r : (HitN'.card : ℝ) +
        ((Finset.univ.filter (fun p : (Fin N' → Fin N') × Fin N' => ¬ trailHitsDP d L_y p.1 p.2)).card : ℝ) =
        (N' : ℝ) ^ N' * (N' : ℝ) := by
      have hnat : HitN'.card + (Finset.univ.filter (fun p : (Fin N' → Fin N') × Fin N' =>
          ¬ trailHitsDP d L_y p.1 p.2)).card = N' ^ N' * N' := by
        simpa [HitN', hcard_univ] using htot
      exact_mod_cast hnat
    unfold unifProb at hfail_le
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow] at hfail_le
    have hden_pos : (0 : ℝ) < (N' : ℝ) ^ N' * (N' : ℝ) := by positivity
    have hfail_mul := (div_le_iff₀ hden_pos).mp hfail_le
    have hfail_mul' : ((Finset.univ.filter (fun p : (Fin N' → Fin N') × Fin N' =>
        ¬ trailHitsDP d L_y p.1 p.2)).card : ℝ) ≤ (3 / 8 : ℝ) * ((N' : ℝ) ^ N' * (N' : ℝ)) := by
      convert hfail_mul using 2
      exact congrArg Finset.card (Finset.ext fun p => by simp)
    linarith
  have hHit_le_r : (HitN'.card : ℝ) ≤ (GoodDown.card : ℝ) * (N' : ℝ) ^ d := by exact_mod_cast hHit_le
  have hN'pos : (0 : ℝ) < (N' : ℝ) := by positivity
  have hN'pow : (N' : ℝ) ^ N' = (N' : ℝ) ^ (N' - d) * (N' : ℝ) ^ d := by
    rw [← pow_add]; congr 1; omega
  have hGood_ge : (5 / 8 : ℝ) * ((N' : ℝ) ^ (N' - d) * (N' : ℝ)) ≤ (GoodDown.card : ℝ) := by
    have h1 : (5 / 8 : ℝ) * ((N' : ℝ) ^ (N' - d) * (N' : ℝ)) * (N' : ℝ) ^ d ≤
        (GoodDown.card : ℝ) * (N' : ℝ) ^ d := by
      rw [hN'pow] at hHit_ge
      linarith
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hN'_ge_78 : (7 / 8 : ℝ) * (N : ℝ) ≤ (N' : ℝ) := by
    have : 7 * N ≤ 8 * N' := by omega
    have h : 7 * (N : ℝ) ≤ 8 * (N' : ℝ) := by exact_mod_cast this
    linarith
  rw [hU_card, hR_card]
  have hpow_nn : 0 ≤ (N' : ℝ) ^ (N' - d) := by positivity
  have hstep : (1 / 2 : ℝ) * ((N' : ℝ) ^ (N' - d) * (N : ℝ)) ≤
      (5 / 8 : ℝ) * ((N' : ℝ) ^ (N' - d) * (N' : ℝ)) := by
    nlinarith
  exact le_trans hstep hGood_ge

/-! ### Theorem 5 (conjunct 1): Finite-`N` SFP lower bound -/

private def treeValSFP {N : ℕ} {S' : Finset (Fin N)} (u : Fin N) : ↥S' ⊕ Unit → Fin N
  | Sum.inl x => x.1
  | Sum.inr () => u

private lemma trailLen_eq_of_first_dp {N d L : ℕ} {f : Fin N → Fin N} {x : Fin N} {k : ℕ}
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
          have := hnonDP 1 le_rfl (by omega)
          simpa using this
        have hfx_not : ¬ ((f x).val < d) := Nat.not_lt.mpr hfx_ndp
        simp only [hfx_not, ↓reduceIte]
        have hrec := ih (L := L') (x := f x) (Nat.succ_pos k') (by omega)
          (fun i hi1 hik => by
            rw [← Function.iterate_succ_apply]
            exact hnonDP (i + 1) (by omega) (by omega))
          (by rw [← Function.iterate_succ_apply]; exact hdp)
        omega

private def goodFcolSFP (N d L : ℕ) (u v : Fin N) : Finset (Fin N → Fin N) :=
  (Finset.univ.filter (fun f : Fin N → Fin N => f u = f v)).filter (fun f =>
    ∃ (T₁ T₂ : Finset (Fin N)),
      ((N : ℝ) ^ 2 / (8 * (d : ℝ) ^ 2) ≤ (T₁.card : ℝ)) ∧
      ((N : ℝ) ^ 2 / (8 * (d : ℝ) ^ 2) ≤ (T₂.card : ℝ)) ∧
      (∀ x ∈ T₁, ∀ z ∈ T₂, trailsCollideAt d L f x z u v))

private def goodFiberSFP (N d : ℕ) (u v : Fin N) (S₁' S₂' : Finset (Fin N)) :
    Finset ((↥S₁' → ↥S₁' ⊕ Unit) × (↥S₂' → ↥S₂' ⊕ Unit) ×
            ((↥(nonDPSet N d \ (insert u S₁' ∪ insert v S₂')) →
              ↥(Finset.univ \ (insert u S₁' ∪ insert v S₂'))) × Fin N) ×
            (↥(dpSet N d) → Fin N)) :=
  let h₁ := Nat.floor (3 * Real.sqrt ((S₁'.card + 1 : ℕ) : ℝ))
  let h₂ := Nat.floor (3 * Real.sqrt ((S₂'.card + 1 : ℕ) : ℝ))
  let R := nonDPSet N d \ (insert u S₁' ∪ insert v S₂')
  let U := Finset.univ \ (insert u S₁' ∪ insert v S₂')
  let L_y := (2 * N) / d
  (Finset.univ.filter (isShallowForest (V := ↥S₁') h₁)) ×ˢ
  ((Finset.univ.filter (isShallowForest (V := ↥S₂') h₂)) ×ˢ
  ((Finset.univ.filter (fun p : (↥R → ↥U) × Fin N =>
    p.2 ∈ U ∧
    ∃ s : ℕ, s ≤ L_y ∧
      (∀ i < s, ∃ _ : ((extMap (fun x : ↥R => (p.1 x).1))^[i] p.2) ∈ R,
        d ≤ ((extMap (fun x : ↥R => (p.1 x).1))^[i] p.2).val) ∧
      ((extMap (fun x : ↥R => (p.1 x).1))^[s] p.2).val < d)) ×ˢ
   Finset.univ))

private def buildFSFP (N d : ℕ) (u v : Fin N) (S₁' S₂' : Finset (Fin N))
    (p₁ : ↥S₁' → ↥S₁' ⊕ Unit) (p₂ : ↥S₂' → ↥S₂' ⊕ Unit)
    (q : ↥(nonDPSet N d \ (insert u S₁' ∪ insert v S₂')) →
         ↥(Finset.univ \ (insert u S₁' ∪ insert v S₂')))
    (y : Fin N) (hD : ↥(dpSet N d) → Fin N) : Fin N → Fin N := fun x =>
  if hx1 : x ∈ S₁' then treeValSFP u (p₁ ⟨x, hx1⟩)
  else if hx2 : x ∈ S₂' then treeValSFP v (p₂ ⟨x, hx2⟩)
  else if hxR : x ∈ nonDPSet N d \ (insert u S₁' ∪ insert v S₂') then (q ⟨x, hxR⟩).1
  else if hxD : x ∈ dpSet N d then hD ⟨x, hxD⟩
  else y

private lemma buildFSFP_props {N d L : ℕ}
    (hd_lo : 8 * N ≤ d ^ 2) (hd_hi : 4 * d ≤ N) (hL : 6 * N ≤ d * L)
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
    (htup : (p₁, p₂, (q, y), hD) ∈ goodFiberSFP N d u v S₁' S₂') :
    let f := buildFSFP N d u v S₁' S₂' p₁ p₂ q y hD
    f ∈ goodFcolSFP N d L u v ∧ branchAnc d f u v = insert u S₁' ∧ branchAnc d f v u = insert v S₂' := by
  have hN2 : 2 ≤ N := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩ |>.trans_eq (Fintype.card_fin N)
  have hd1 : 1 ≤ d := by nlinarith
  have hL1 : 1 ≤ L := by nlinarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  set A : Finset (Fin N) := ((nonDPSet N d).erase u).erase v
  set D : Finset (Fin N) := dpSet N d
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
    rw [Finset.disjoint_left]
    intro x hx1 hx2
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
  have hhtup3 := Finset.mem_product.mp hhtup2.2
  have hqy_good := (Finset.mem_filter.mp hhtup3.1).2
  have hfu : f u = y := by
    simp [f, buildFSFP, huS₁', huS₂', huD, D]
  have hfv : f v = y := by
    simp [f, buildFSFP, hvS₁', hvS₂', hvD, D]
  have hR_eq : R = A \ (S₁' ∪ S₂') := by
    ext x
    simp only [R, S₁, S₂, A, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
      Finset.mem_erase]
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
      f^[t] x.1 = treeValSFP u ((sumStep p₁)^[t] (Sum.inl x)) ∧
      (∀ i < t, f^[i] x.1 ∈ S₁') := by
    intro x t
    induction t with
    | zero => intro _; exact ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ t ih =>
      intro hnot
      obtain ⟨hprev, hmem_prev⟩ := ih (fun i hi => hnot i (by omega))
      have hnot_t : ((sumStep p₁)^[t] (Sum.inl x)).isRight = false := hnot t (Nat.lt_succ_self t)
      cases hz : (sumStep p₁)^[t] (Sum.inl x) with
      | inr r => rw [hz] at hnot_t; simp at hnot_t
      | inl w =>
        rw [hz] at hprev
        have hfx : f w.1 = treeValSFP u (p₁ w) := by simp [f, buildFSFP, w.2]
        refine ⟨?_, ?_⟩
        · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hprev, hz]
          exact hfx
        · intro i hi
          by_cases hit : i < t
          · exact hmem_prev i hit
          · have hi_eq : i = t := by omega
            subst hi_eq; rw [hprev]; exact w.2
  have hsim2 : ∀ (x : ↥S₂') (t : ℕ),
      (∀ i < t, ((sumStep p₂)^[i] (Sum.inl x)).isRight = false) →
      f^[t] x.1 = treeValSFP v ((sumStep p₂)^[t] (Sum.inl x)) ∧
      (∀ i < t, f^[i] x.1 ∈ S₂') := by
    intro x t
    induction t with
    | zero => intro _; exact ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ t ih =>
      intro hnot
      obtain ⟨hprev, hmem_prev⟩ := ih (fun i hi => hnot i (by omega))
      have hnot_t : ((sumStep p₂)^[t] (Sum.inl x)).isRight = false := hnot t (Nat.lt_succ_self t)
      cases hz : (sumStep p₂)^[t] (Sum.inl x) with
      | inr r => rw [hz] at hnot_t; simp at hnot_t
      | inl w =>
        rw [hz] at hprev
        have hwn1 : w.1 ∉ S₁' := fun h => Finset.disjoint_left.mp hdisj' h w.2
        have hfx : f w.1 = treeValSFP v (p₂ w) := by simp [f, buildFSFP, hwn1, w.2]
        refine ⟨?_, ?_⟩
        · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hprev, hz]
          exact hfx
        · intro i hi
          by_cases hit : i < t
          · exact hmem_prev i hit
          · have hi_eq : i = t := by omega
            subst hi_eq; rw [hprev]; exact w.2
  have hb1 : branchAnc d f u v = S₁ := by
    rw [branchAnc_eq_ancOn]
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨t, hA, htu⟩ := (Finset.mem_filter.mp hx).2
      clear hx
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
          · have hfx : f x = treeValSFP v (p₂ ⟨x, hx2⟩) := by simp [f, buildFSFP, hx1, hx2]
            have hinS2 : f x ∈ S₂ := by
              rw [hfx]
              cases p₂ ⟨x, hx2⟩ with
              | inl w => exact Finset.mem_insert_of_mem w.2
              | inr r => cases r; exact Finset.mem_insert_self v S₂'
            exact Finset.disjoint_left.mp hdisjS hnext hinS2
          · have hxR : x ∈ R := by
              rw [hR_eq]; exact Finset.mem_sdiff.mpr ⟨hxA, fun h => by
                rcases Finset.mem_union.mp h with h1 | h2
                · exact hx1 h1
                · exact hx2 h2⟩
            have hxR' : x ∈ nonDPSet N d \ (insert u S₁' ∪ insert v S₂') := hxR
            have hfx : f x = (q ⟨x, hxR'⟩).1 := by simp only [f, buildFSFP, hx1, hx2, hxR', ↓reduceDIte]
            have hnotU : (q ⟨x, hxR'⟩).1 ∉ S₁ ∪ S₂ := (Finset.mem_sdiff.mp (q ⟨x, hxR'⟩).2).2
            exact hnotU (Finset.mem_union_left S₂ (hfx ▸ hnext))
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
        | inl w => have hsp := Nat.find_spec hex; rw [hz] at hsp; simp at hsp
        | inr r => cases r; rfl
  have hb2 : branchAnc d f v u = S₂ := by
    rw [branchAnc_eq_ancOn, Finset.erase_right_comm]
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨t, hA, htv⟩ := (Finset.mem_filter.mp hx).2
      clear hx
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
          · have hfx : f x = treeValSFP u (p₁ ⟨x, hx1⟩) := by simp [f, buildFSFP, hx1]
            have hinS1 : f x ∈ S₁ := by
              rw [hfx]
              cases p₁ ⟨x, hx1⟩ with
              | inl w => exact Finset.mem_insert_of_mem w.2
              | inr r => cases r; exact Finset.mem_insert_self u S₁'
            exact Finset.disjoint_left.mp hdisjS hinS1 hnext
          · have hxR : x ∈ R := by
              rw [hR_eq]; exact Finset.mem_sdiff.mpr ⟨hxA, fun h => by
                rcases Finset.mem_union.mp h with h1 | h2
                · exact hx1 h1
                · exact hx2 h2⟩
            have hxR' : x ∈ nonDPSet N d \ (insert u S₁' ∪ insert v S₂') := hxR
            have hfx : f x = (q ⟨x, hxR'⟩).1 := by simp only [f, buildFSFP, hx1, hx2, hxR', ↓reduceDIte]
            have hnotU : (q ⟨x, hxR'⟩).1 ∉ S₁ ∪ S₂ := (Finset.mem_sdiff.mp (q ⟨x, hxR'⟩).2).2
            exact hnotU (Finset.mem_union_right S₁ (hfx ▸ hnext))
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
        | inl w => have hsp := Nat.find_spec hex; rw [hz] at hsp; simp at hsp
        | inr r => cases r; rfl
  refine ⟨?_, hb1, hb2⟩
  set h₁ := Nat.floor (3 * Real.sqrt ((S₁'.card + 1 : ℕ) : ℝ))
  set h₂ := Nat.floor (3 * Real.sqrt ((S₂'.card + 1 : ℕ) : ℝ))
  let T₁ : Finset (Fin N) :=
    insert u ((Finset.univ.filter (fun x : ↥S₁' => ((sumStep p₁)^[h₁] (Sum.inl x)).isRight = true)).image Subtype.val)
  let T₂ : Finset (Fin N) :=
    insert v ((Finset.univ.filter (fun x : ↥S₂' => ((sumStep p₂)^[h₂] (Sum.inl x)).isRight = true)).image Subtype.val)
  have hh_bound : ∀ k : ℕ, k ≤ b → Nat.floor (3 * Real.sqrt (k : ℝ)) + 1 + L_y ≤ L := by
    intro k hkb
    have hkb_r : (k : ℝ) ≤ (N : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2) := by
      have hkb' : (k : ℝ) ≤ (b : ℝ) := by exact_mod_cast hkb
      exact le_trans hkb' (Nat.floor_le (by positivity))
    have hsqrt_le : Real.sqrt (k : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
      have h1 : (k : ℝ) ≤ ((N : ℝ) / (d : ℝ)) ^ 2 := by
        rw [div_pow]; linarith [show (N : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2) ≤ (N : ℝ) ^ 2 / (d : ℝ) ^ 2 by
          have : 0 ≤ (N : ℝ) ^ 2 / (d : ℝ) ^ 2 := by positivity
          linarith [show (N : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2) = (1 / 2 : ℝ) * ((N : ℝ) ^ 2 / (d : ℝ) ^ 2) by ring]]
      exact (Real.sqrt_le_left (by positivity)).mpr h1
    have hh_r : (Nat.floor (3 * Real.sqrt (k : ℝ)) : ℝ) ≤ 3 * ((N : ℝ) / (d : ℝ)) :=
      le_trans (Nat.floor_le (by positivity)) (by linarith)
    have hLy_r : (L_y : ℝ) ≤ 2 * ((N : ℝ) / (d : ℝ)) := by
      have : d * L_y ≤ 2 * N := Nat.mul_div_le (2 * N) d
      have h : (d : ℝ) * (L_y : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast this
      rw [mul_div_assoc', le_div_iff₀ hdpos]; linarith
    have h1_le : (1 : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
      rw [one_le_div hdpos]; exact_mod_cast (show d ≤ N by omega)
    have hL_ge : 6 * ((N : ℝ) / (d : ℝ)) ≤ (L : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ hdpos]
      have h0 : ((6 * N : ℕ) : ℝ) ≤ ((d * L : ℕ) : ℝ) := by exact_mod_cast hL
      push_cast at h0
      linarith
    have htot_r : ((Nat.floor (3 * Real.sqrt (k : ℝ)) + 1 + L_y : ℕ) : ℝ) ≤ (L : ℝ) := by
      push_cast; linarith
    exact_mod_cast htot_r
  obtain ⟨_, s, hs_le, hs_R, hs_dp⟩ := hqy_good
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
      simp only [f, buildFSFP, extMap, hzn1, hzn2, hR_i', hR_i'', ↓reduceDIte]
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
      intro hmem
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
      exact hr0 (hx ▸ x.2)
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
    have hsh2 := hsh.2
    rw [Fintype.card_coe] at hsh2
    have ha_ge : (N : ℝ) ^ 2 / (4 * (d : ℝ) ^ 2) ≤ ((S'.card + 1 : ℕ) : ℝ) := by
      have hlo' : (a : ℝ) ≤ ((S'.card + 1 : ℕ) : ℝ) := by exact_mod_cast hlo
      exact le_trans (Nat.le_ceil _) hlo'
    have hhalf_eq : (N : ℝ) ^ 2 / (8 * (d : ℝ) ^ 2) = ((N : ℝ) ^ 2 / (4 * (d : ℝ) ^ 2)) / 2 := by ring
    push_cast at hsh2 ha_ge ⊢
    linarith
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfu.trans hfv.symm⟩,
    T₁, T₂, hT_size huS₁' hk1_lo hp₁_sh, hT_size hvS₂' hk2_lo hp₂_sh, ?_⟩
  intro x hx z hz
  have hreach1 : ∃ t₁ ≤ h₁, f^[t₁] x = u ∧ trailLen d f L x = t₁ + 1 + s := by
    rcases Finset.mem_insert.mp hx with hx_eq | hx_img
    · rw [hx_eq]
      refine ⟨0, Nat.zero_le _, rfl, ?_⟩
      refine trailLen_eq_of_first_dp (by omega) (by have := hh_bound (S₁'.card + 1) hk1_hi; omega) ?_ ?_
      · intro i hi1 hik
        have hiter : f^[i] u = f^[i - 1] y := by
          conv_lhs => rw [show i = (i - 1) + 1 by omega]
          rw [Function.iterate_succ_apply, hfu]
        rw [hiter, hdown_sim (i - 1) (by omega)]
        exact (hs_R (i - 1) (by omega)).2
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
      refine trailLen_eq_of_first_dp (by omega) (by have := hh_bound (S₁'.card + 1) hk1_hi; omega) ?_ ?_
      · intro i hi1 hik
        by_cases hit : i < t₁
        · exact hS₁'_ndp _ (hmem i hit)
        · by_cases hieq : i = t₁
          · rw [hieq, hfx_u]; exact hu
          · have hiter : f^[i] x'.1 = f^[i - t₁ - 1] y := by
              have hsp : i = (i - t₁ - 1) + 1 + t₁ := by omega
              conv_lhs => rw [hsp]
              rw [Function.iterate_add_apply, hfx_u, Function.iterate_succ_apply, hfu]
            rw [hiter, hdown_sim (i - t₁ - 1) (by omega)]
            exact (hs_R (i - t₁ - 1) (by omega)).2
      · have hiter : f^[t₁ + 1 + s] x'.1 = f^[s] y := by
          rw [show t₁ + 1 + s = (s + 1) + t₁ by omega, Function.iterate_add_apply, hfx_u,
            Function.iterate_succ_apply, hfu]
        rw [hiter, hdown_sim s le_rfl]; exact hs_dp
  have hreach2 : ∃ t₂ ≤ h₂, f^[t₂] z = v ∧ trailLen d f L z = t₂ + 1 + s := by
    rcases Finset.mem_insert.mp hz with hz_eq | hz_img
    · rw [hz_eq]
      refine ⟨0, Nat.zero_le _, rfl, ?_⟩
      refine trailLen_eq_of_first_dp (by omega) (by have := hh_bound (S₂'.card + 1) hk2_hi; omega) ?_ ?_
      · intro i hi1 hik
        have hiter : f^[i] v = f^[i - 1] y := by
          conv_lhs => rw [show i = (i - 1) + 1 by omega]
          rw [Function.iterate_succ_apply, hfv]
        rw [hiter, hdown_sim (i - 1) (by omega)]
        exact (hs_R (i - 1) (by omega)).2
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
      refine trailLen_eq_of_first_dp (by omega) (by have := hh_bound (S₂'.card + 1) hk2_hi; omega) ?_ ?_
      · intro i hi1 hik
        by_cases hit : i < t₂
        · exact hS₂'_ndp _ (hmem i hit)
        · by_cases hieq : i = t₂
          · rw [hieq, hfz_v]; exact hv
          · have hiter : f^[i] z'.1 = f^[i - t₂ - 1] y := by
              have hsp : i = (i - t₂ - 1) + 1 + t₂ := by omega
              conv_lhs => rw [hsp]
              rw [Function.iterate_add_apply, hfz_v, Function.iterate_succ_apply, hfv]
            rw [hiter, hdown_sim (i - t₂ - 1) (by omega)]
            exact (hs_R (i - t₂ - 1) (by omega)).2
      · have hiter : f^[t₂ + 1 + s] z'.1 = f^[s] y := by
          rw [show t₂ + 1 + s = (s + 1) + t₂ by omega, Function.iterate_add_apply, hfz_v,
            Function.iterate_succ_apply, hfv]
        rw [hiter, hdown_sim s le_rfl]; exact hs_dp
  obtain ⟨t₁, _, hfx_u, hlen1⟩ := hreach1
  obtain ⟨t₂, _, hfz_v, hlen2⟩ := hreach2
  have hdp1 : f^[trailLen d f L x] x = f^[s] y := by
    rw [hlen1, show t₁ + 1 + s = (s + 1) + t₁ by omega, Function.iterate_add_apply, hfx_u,
      Function.iterate_succ_apply, hfu]
  have hdp2 : f^[trailLen d f L z] z = f^[s] y := by
    rw [hlen2, show t₂ + 1 + s = (s + 1) + t₂ by omega, Function.iterate_add_apply, hfz_v,
      Function.iterate_succ_apply, hfv]
  have hdp_val : (f^[s] y).val < d := by rw [hdown_sim s le_rfl]; exact hs_dp
  exact ⟨⟨hL1, by rw [hdp1]; exact hdp_val⟩, ⟨hL1, by rw [hdp2]; exact hdp_val⟩,
    hdp1.trans hdp2.symm, huv, hfu.trans hfv.symm,
    ⟨t₁, by omega, hfx_u⟩, ⟨t₂, by omega, hfz_v⟩⟩

/-- **Theorem 5 (conjunct 1).** Finite-`N` lower bound on `pGold` for symmetric SFP. -/
theorem sfp_pGold_lower_bound {N d L w K₂ : ℕ}
    (_hw : 1 ≤ w) (_hK₂ : 1 ≤ K₂) (hd_lo : 8 * N ≤ d ^ 2) (hd_hi : 4 * d ≤ N) (hL : 6 * N ≤ d * L)
    (u v : Fin N) (huv : u ≠ v) (hu : d ≤ u.val) (hv : d ≤ v.val) :
    let Fcol := Finset.univ.filter (fun f : Fin N → Fin N => f u = f v)
    let pGold : ℝ :=
      ((Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin w → Fin N) × (Fin K₂ → Fin N) =>
        p.1 u = p.1 v ∧ sfpDetects (d := d) (L := L) p.1 p.2.1 p.2.2 u v)).card : ℝ) /
        ((Fcol.card : ℝ) * (N : ℝ) ^ (w + K₂))
    let r₁ : ℝ := (w : ℝ) * (N : ℝ) / (8 * (d : ℝ) ^ 2)
    let r₂ : ℝ := (K₂ : ℝ) * (N : ℝ) / (8 * (d : ℝ) ^ 2)
    (1 / 2048 : ℝ) * ((d : ℝ) / (N : ℝ)) ^ 2 * (r₁ / (1 + r₁)) * (r₂ / (1 + r₂)) ≤ pGold := by
  intro Fcol pGold r₁ r₂
  have hN2 : 2 ≤ N := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩ |>.trans_eq (Fintype.card_fin N)
  have hd1 : 1 ≤ d := by nlinarith
  have hd32 : 32 ≤ d := by nlinarith
  have hN128 : 128 ≤ N := by omega
  have hdN2 : d + 2 ≤ N := by omega
  have hL1 : 1 ≤ L := by nlinarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  set M := N - d
  set A : Finset (Fin N) := ((nonDPSet N d).erase u).erase v
  set D : Finset (Fin N) := dpSet N d
  have hu_nonDP : u ∈ nonDPSet N d := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
  have hv_nonDP : v ∈ nonDPSet N d := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
  have hv_erase : v ∈ (nonDPSet N d).erase u := Finset.mem_erase.mpr ⟨huv.symm, hv_nonDP⟩
  have huA : u ∉ A := fun h => Finset.notMem_erase u (nonDPSet N d) (Finset.mem_of_mem_erase h)
  have hvA : v ∉ A := Finset.notMem_erase v ((nonDPSet N d).erase u)
  have huD : u ∉ D := by simp [D, dpSet]; omega
  have hvD : v ∉ D := by simp [D, dpSet]; omega
  have hAcard : A.card = M - 2 := by
    rw [Finset.card_erase_of_mem hv_erase, Finset.card_erase_of_mem hu_nonDP, card_nonDPSet (by omega)]
    omega
  have hDcard : D.card = d := card_dpSet (by omega)
  have hwin := jointTreeProb_window_sum_lower_bound hN2 hd_lo hd_hi
  set a : ℕ := Nat.ceil ((N : ℝ) ^ 2 / (4 * (d : ℝ) ^ 2))
  set b : ℕ := Nat.floor ((N : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2))
  set L_y : ℕ := (2 * N) / d
  obtain ⟨ha4, hab, h2b_N8, h2b_M, hwin_sum⟩ := hwin
  -- Define the "good function" set `GoodFcol ⊆ Fcol`: maps admitting shallow disjoint trees of size `≥ N^2 / (8 d^2)`
  -- whose vertices all collide at `(u, v)` under `trailsCollideAt d L f`.
  let GoodFcol : Finset (Fin N → Fin N) := goodFcolSFP N d L u v
  -- Step 1: For every `f ∈ GoodFcol`, the fraction of `(x₁, x₂)` where `sfpDetects` holds is `≥ (r₁/(1+r₁))*(r₂/(1+r₂))`.
  have hper_good_f : ∀ f ∈ GoodFcol,
      (r₁ / (1 + r₁)) * (r₂ / (1 + r₂)) * (N : ℝ) ^ (w + K₂) ≤
        ((Finset.univ.filter (fun p : (Fin w → Fin N) × (Fin K₂ → Fin N) =>
          sfpDetects (d := d) (L := L) f p.1 p.2 u v)).card : ℝ) := by
    intro f hf
    dsimp only [GoodFcol, goodFcolSFP] at hf
    obtain ⟨T₁, T₂, hT₁, hT₂, hcol⟩ := (Finset.mem_filter.mp hf).2
    let Hit1 := Finset.univ.filter (fun x₁ : Fin w → Fin N => ∃ i : Fin w, x₁ i ∈ T₁)
    let Hit2 := Finset.univ.filter (fun x₂ : Fin K₂ → Fin N => ∃ j : Fin K₂, x₂ j ∈ T₂)
    have hsub : Hit1 ×ˢ Hit2 ⊆ Finset.univ.filter (fun p : (Fin w → Fin N) × (Fin K₂ → Fin N) =>
        sfpDetects (d := d) (L := L) f p.1 p.2 u v) := by
      intro ⟨x₁, x₂⟩ hp
      obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hp
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hx1).2
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hx2).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨i, j, Or.inl (hcol _ hi _ hj)⟩⟩
    have hhit_card : ∀ {m : ℕ} (T : Finset (Fin N)),
        ((Finset.univ.filter (fun x : Fin m → Fin N => ∃ i : Fin m, x i ∈ T)).card : ℝ) =
          (N : ℝ) ^ m * (1 - (1 - (T.card : ℝ) / (N : ℝ)) ^ m) := by
      intro m T
      let Miss := Finset.univ.filter (fun x : Fin m → Fin N => ∀ i : Fin m, x i ∉ T)
      have hMiss_card : Miss.card = (N - T.card) ^ m := by
        let e : ↥Miss ≃ (Fin m → ↥(Finset.univ \ T)) :=
          { toFun := fun ⟨x, hx⟩ i =>
              ⟨x i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2 i⟩⟩
            invFun := fun g =>
              ⟨fun i => (g i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i =>
                (Finset.mem_sdiff.mp (g i).2).2⟩⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun _ => rfl }
        have hc := Fintype.card_congr e
        rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
          Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin] at hc
        exact hc
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin m → Fin N)))
        (fun x : Fin m → Fin N => ∃ i : Fin m, x i ∈ T)
      have hneg_eq : Finset.univ.filter (fun x : Fin m → Fin N => ¬ ∃ i : Fin m, x i ∈ T) = Miss := by
        ext x; simp [Miss]
      rw [hneg_eq, hMiss_card, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at htot
      have htot_r : ((Finset.univ.filter (fun x : Fin m → Fin N => ∃ i : Fin m, x i ∈ T)).card : ℝ) +
          ((N - T.card : ℕ) : ℝ) ^ m = (N : ℝ) ^ m := by exact_mod_cast htot
      have hTle : T.card ≤ N := by
        have := Finset.card_le_univ T; simpa using this
      have hsub_r : 1 - (T.card : ℝ) / (N : ℝ) = ((N - T.card : ℕ) : ℝ) / (N : ℝ) := by
        rw [Nat.cast_sub hTle]; field_simp [hNpos.ne']
      rw [hsub_r, div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (by positivity)]
      linarith
    have h1_ge : r₁ / (1 + r₁) ≤ 1 - (1 - (T₁.card : ℝ) / (N : ℝ)) ^ w := by
      have hp0 : 0 ≤ (T₁.card : ℝ) / (N : ℝ) := by positivity
      have hp1 : (T₁.card : ℝ) / (N : ℝ) ≤ 1 := by
        rw [div_le_one hNpos]; exact_mod_cast (show T₁.card ≤ N by simpa using Finset.card_le_univ T₁)
      have hr1_le : r₁ ≤ (w : ℝ) * ((T₁.card : ℝ) / (N : ℝ)) := by
        dsimp only [r₁]
        have h1 := div_le_div_of_nonneg_right hT₁ hNpos.le
        have h2 : (N : ℝ) ^ 2 / (8 * (d : ℝ) ^ 2) / (N : ℝ) = (N : ℝ) / (8 * (d : ℝ) ^ 2) := by
          field_simp [hNpos.ne', hdpos.ne']
        rw [h2] at h1
        have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg w)
        linarith [show (w : ℝ) * ((N : ℝ) / (8 * (d : ℝ) ^ 2)) = (w : ℝ) * (N : ℝ) / (8 * (d : ℝ) ^ 2) by ring]
      exact le_trans (div_one_add_mono (by positivity) hr1_le) (one_sub_pow_ge_div hp0 hp1 w)
    have h2_ge : r₂ / (1 + r₂) ≤ 1 - (1 - (T₂.card : ℝ) / (N : ℝ)) ^ K₂ := by
      have hp0 : 0 ≤ (T₂.card : ℝ) / (N : ℝ) := by positivity
      have hp1 : (T₂.card : ℝ) / (N : ℝ) ≤ 1 := by
        rw [div_le_one hNpos]; exact_mod_cast (show T₂.card ≤ N by simpa using Finset.card_le_univ T₂)
      have hr2_le : r₂ ≤ (K₂ : ℝ) * ((T₂.card : ℝ) / (N : ℝ)) := by
        dsimp only [r₂]
        have h1 := div_le_div_of_nonneg_right hT₂ hNpos.le
        have h2 : (N : ℝ) ^ 2 / (8 * (d : ℝ) ^ 2) / (N : ℝ) = (N : ℝ) / (8 * (d : ℝ) ^ 2) := by
          field_simp [hNpos.ne', hdpos.ne']
        rw [h2] at h1
        have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg K₂)
        linarith [show (K₂ : ℝ) * ((N : ℝ) / (8 * (d : ℝ) ^ 2)) = (K₂ : ℝ) * (N : ℝ) / (8 * (d : ℝ) ^ 2) by ring]
      exact le_trans (div_one_add_mono (by positivity) hr2_le) (one_sub_pow_ge_div hp0 hp1 K₂)
    have hcard_le : ((Hit1 ×ˢ Hit2).card : ℝ) ≤
        ((Finset.univ.filter (fun p : (Fin w → Fin N) × (Fin K₂ → Fin N) =>
          sfpDetects (d := d) (L := L) f p.1 p.2 u v)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    rw [Finset.card_product, Nat.cast_mul, hhit_card T₁, hhit_card T₂] at hcard_le
    refine le_trans ?_ hcard_le
    have hmul := mul_le_mul h1_ge h2_ge (by positivity) (by
      have hp0 : 0 ≤ (T₁.card : ℝ) / (N : ℝ) := by positivity
      have hp1 : (T₁.card : ℝ) / (N : ℝ) ≤ 1 := by
        rw [div_le_one hNpos]; exact_mod_cast (show T₁.card ≤ N by simpa using Finset.card_le_univ T₁)
      linarith [pow_le_one₀ (by linarith) (by linarith : 1 - (T₁.card : ℝ) / (N : ℝ) ≤ 1) (n := w)])
    have hpow_add : (N : ℝ) ^ (w + K₂) = (N : ℝ) ^ w * (N : ℝ) ^ K₂ := pow_add _ _ _
    rw [hpow_add]
    have hmul' := mul_le_mul_of_nonneg_right hmul (show (0 : ℝ) ≤ (N : ℝ) ^ w * (N : ℝ) ^ K₂ by positivity)
    linarith
  -- Step 2: Lower bound `GoodFcol.card / Fcol.card ≥ (1 / 2048) * (d / N)^2` via explicit injection.
  -- Define for fixed `(S₁', S₂')` disjoint subsets of `A` of sizes `k₁ - 1, k₂ - 1` (`k₁, k₂ ∈ Icc a b`)
  -- the set of good tuples `(p₁, p₂, q, y*, hD)` mapping injectively into `GoodFcol`.
  let PairIdx : Finset (Σ _ : Finset (Fin N), Finset (Fin N)) :=
    (Finset.Icc a b).biUnion (fun k₁ =>
      (Finset.Icc a b).biUnion (fun k₂ =>
        (A.powersetCard (k₁ - 1)).sigma (fun S₁' => (A \ S₁').powersetCard (k₂ - 1))))
  let GoodFiber (S₁' S₂' : Finset (Fin N)) := goodFiberSFP N d u v S₁' S₂'
  let buildF (S₁' S₂' : Finset (Fin N)) := buildFSFP N d u v S₁' S₂'
  have hbuild_props : ∀ (S₁' S₂' : Finset (Fin N)),
      S₁' ⊆ A → S₂' ⊆ A → Disjoint S₁' S₂' →
      a ≤ S₁'.card + 1 → S₁'.card + 1 ≤ b → a ≤ S₂'.card + 1 → S₂'.card + 1 ≤ b →
      ∀ tup ∈ GoodFiber S₁' S₂',
        let f := buildF S₁' S₂' tup.1 tup.2.1 tup.2.2.1.1 tup.2.2.1.2 tup.2.2.2
        f ∈ GoodFcol ∧ branchAnc d f u v = insert u S₁' ∧ branchAnc d f v u = insert v S₂' :=
    fun S₁' S₂' h1 h2 h3 h4 h5 h6 h7 ⟨p₁, p₂, ⟨q, y⟩, hD⟩ htup =>
      buildFSFP_props hd_lo hd_hi hL huv hu hv S₁' S₂' h1 h2 h3 h4 h5 h6 h7 p₁ p₂ q y hD htup
  -- Build the total injection from `Σ idx ∈ PairIdx, GoodFiber idx.1 idx.2` into `GoodFcol`.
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
  let Domain := PairIdx.sigma (fun idx => GoodFiber idx.1 idx.2)
  have hDom_le_Good : Domain.card ≤ GoodFcol.card := by
    let phi : ↥Domain → ↥GoodFcol := fun ⟨⟨⟨S₁', S₂'⟩, tup⟩, hmem⟩ =>
      have hidx := (Finset.mem_sigma.mp hmem).1
      have htup := (Finset.mem_sigma.mp hmem).2
      have hp := hPairIdx_mem ⟨S₁', S₂'⟩ hidx
      ⟨buildF S₁' S₂' tup.1 tup.2.1 tup.2.2.1.1 tup.2.2.1.2 tup.2.2.2,
        (hbuild_props S₁' S₂' hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
          hp.2.2.2.2.2.1 hp.2.2.2.2.2.2 tup htup).1⟩
    have hphi_inj : Function.Injective phi := by
      intro ⟨⟨⟨S₁', S₂'⟩, tup₁⟩, hmem₁⟩ ⟨⟨⟨T₁', T₂'⟩, tup₂⟩, hmem₂⟩ heq
      have hp₁ := hPairIdx_mem ⟨S₁', S₂'⟩ (Finset.mem_sigma.mp hmem₁).1
      have hp₂ := hPairIdx_mem ⟨T₁', T₂'⟩ (Finset.mem_sigma.mp hmem₂).1
      have hb₁ := hbuild_props S₁' S₂' hp₁.1 hp₁.2.1 hp₁.2.2.1 hp₁.2.2.2.1 hp₁.2.2.2.2.1
        hp₁.2.2.2.2.2.1 hp₁.2.2.2.2.2.2 tup₁ (Finset.mem_sigma.mp hmem₁).2
      have hb₂ := hbuild_props T₁' T₂' hp₂.1 hp₂.2.1 hp₂.2.2.1 hp₂.2.2.2.1 hp₂.2.2.2.2.1
        hp₂.2.2.2.2.2.1 hp₂.2.2.2.2.2.2 tup₂ (Finset.mem_sigma.mp hmem₂).2
      have hf_eq : buildF S₁' S₂' tup₁.1 tup₁.2.1 tup₁.2.2.1.1 tup₁.2.2.1.2 tup₁.2.2.2 =
          buildF T₁' T₂' tup₂.1 tup₂.2.1 tup₂.2.2.1.1 tup₂.2.2.1.2 tup₂.2.2.2 :=
        congrArg Subtype.val heq
      have hS1_eq : S₁' = T₁' := by
        have h1 : insert u S₁' = insert u T₁' := hb₁.2.1.symm.trans ((congrArg (fun f => branchAnc d f u v) hf_eq).trans hb₂.2.1)
        have hu1 : u ∉ S₁' := fun h => huA (hp₁.1 h)
        have hu2 : u ∉ T₁' := fun h => huA (hp₂.1 h)
        rw [← Finset.erase_insert hu1, h1, Finset.erase_insert hu2]
      have hS2_eq : S₂' = T₂' := by
        have h2 : insert v S₂' = insert v T₂' := hb₁.2.2.symm.trans ((congrArg (fun f => branchAnc d f v u) hf_eq).trans hb₂.2.2)
        have hv1 : v ∉ S₂' := fun h => hvA (hp₁.2.1 h)
        have hv2 : v ∉ T₂' := fun h => hvA (hp₂.2.1 h)
        rw [← Finset.erase_insert hv1, h2, Finset.erase_insert hv2]
      subst hS1_eq; subst hS2_eq
      rcases tup₁ with ⟨p₁a, p₂a, ⟨qa, ya⟩, hDa⟩
      rcases tup₂ with ⟨p₁b, p₂b, ⟨qb, yb⟩, hDb⟩
      have huS₁' : u ∉ S₁' := fun h => huA (hp₁.1 h)
      have hvS₂' : v ∉ S₂' := fun h => hvA (hp₁.2.1 h)
      have hp1_eq : p₁a = p₁b := by
        funext x
        have hval := congrFun hf_eq x.1
        simp only [buildF, buildFSFP, x.2, ↓reduceDIte] at hval
        cases h1 : p₁a x with
        | inl w1 =>
          cases h2 : p₁b x with
          | inl w2 =>
            rw [h1, h2] at hval; exact congrArg Sum.inl (Subtype.ext hval)
          | inr r2 =>
            cases r2; rw [h1, h2] at hval; dsimp only [treeValSFP] at hval
            exfalso; exact huS₁' (hval ▸ w1.2)
        | inr r1 =>
          cases h2 : p₁b x with
          | inl w2 =>
            cases r1; rw [h1, h2] at hval; dsimp only [treeValSFP] at hval
            exfalso; exact huS₁' (hval.symm ▸ w2.2)
          | inr r2 => cases r1; cases r2; rfl
      have hp2_eq : p₂a = p₂b := by
        funext x
        have hxn1 : x.1 ∉ S₁' := fun h => Finset.disjoint_left.mp hp₁.2.2.1 h x.2
        have hval := congrFun hf_eq x.1
        simp only [buildF, buildFSFP, hxn1, x.2, ↓reduceDIte] at hval
        cases h1 : p₂a x with
        | inl w1 =>
          cases h2 : p₂b x with
          | inl w2 =>
            rw [h1, h2] at hval; exact congrArg Sum.inl (Subtype.ext hval)
          | inr r2 =>
            cases r2; rw [h1, h2] at hval; dsimp only [treeValSFP] at hval
            exfalso; exact hvS₂' (hval ▸ w1.2)
        | inr r1 =>
          cases h2 : p₂b x with
          | inl w2 =>
            cases r1; rw [h1, h2] at hval; dsimp only [treeValSFP] at hval
            exfalso; exact hvS₂' (hval.symm ▸ w2.2)
          | inr r2 => cases r1; cases r2; rfl
      have hq_eq : qa = qb := by
        funext x
        have hxn1 : x.1 ∉ S₁' := fun h => (Finset.mem_sdiff.mp x.2).2 (Finset.mem_union_left _ (Finset.mem_insert_of_mem h))
        have hxn2 : x.1 ∉ S₂' := fun h => (Finset.mem_sdiff.mp x.2).2 (Finset.mem_union_right _ (Finset.mem_insert_of_mem h))
        have hval := congrFun hf_eq x.1
        simp only [buildF, buildFSFP, hxn1, hxn2, x.2, ↓reduceDIte] at hval
        exact Subtype.ext hval
      have hy_eq : ya = yb := by
        have huS₂' : u ∉ S₂' := fun h => huA (hp₁.2.1 h)
        have huR : u ∉ nonDPSet N d \ (insert u S₁' ∪ insert v S₂') :=
          fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_insert_self u S₁'))
        have huD' : u ∉ dpSet N d := huD
        have hval := congrFun hf_eq u
        simp only [buildF, buildFSFP, huS₁', huS₂', huR, huD', ↓reduceDIte] at hval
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
        simp only [buildF, buildFSFP, hxn1, hxn2, hxnR, x.2, ↓reduceDIte] at hval
        exact hval
      subst hp1_eq; subst hp2_eq; subst hq_eq; subst hy_eq; subst hhD_eq
      rfl
    have hc := Fintype.card_le_of_injective phi hphi_inj
    rwa [Fintype.card_coe, Fintype.card_coe] at hc
  -- Lower bound `Domain.card` by `(1 / 8) * Fcol.card * ∑_{k₁, k₂ ∈ Icc a b} jointTreeProb N d k₁ k₂`.
  have hGood_prob : (1 / 1024 : ℝ) * ((d : ℝ) / (N : ℝ)) ^ 2 ≤ (GoodFcol.card : ℝ) / (Fcol.card : ℝ) := by
    have hFcol_pos : (0 : ℝ) < (Fcol.card : ℝ) := by rw [card_Fcol_eq huv]; positivity
    have hfiber_ge : ∀ idx ∈ PairIdx,
        let k₁ := idx.1.card + 1
        let k₂ := idx.2.card + 1
        (1 / 8 : ℝ) * ((k₁ : ℝ) ^ (k₁ - 2) * (k₂ : ℝ) ^ (k₂ - 2) *
            ((N - k₁ - k₂ : ℕ) : ℝ) ^ (M - k₁ - k₂) * (N : ℝ) ^ (d + 1)) ≤
          ((GoodFiber idx.1 idx.2).card : ℝ) := by
      intro ⟨S₁', S₂'⟩ hidx k₁ k₂
      have hp := hPairIdx_mem ⟨S₁', S₂'⟩ hidx
      have huS₁' : u ∉ S₁' := fun h => huA (hp.1 h)
      have hvS₂' : v ∉ S₂' := fun h => hvA (hp.2.1 h)
      have hdisjS : Disjoint (insert u S₁') (insert v S₂') := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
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
      have hdown := downstream_walk_good_prob hN2 hd_lo hd_hi hS1_sub hS2_sub hdisjS (by
        rw [hS1_card, hS2_card]; omega)
      have hU_c : (Finset.univ \ (insert u S₁' ∪ insert v S₂')).card = N - k₁ - k₂ := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_union_of_disjoint hdisjS, hS1_card, hS2_card, Nat.sub_add_eq]
      have hR_c : (nonDPSet N d \ (insert u S₁' ∪ insert v S₂')).card = M - k₁ - k₂ := by
        rw [Finset.card_sdiff_of_subset (Finset.union_subset hS1_sub hS2_sub), card_nonDPSet (by omega),
          Finset.card_union_of_disjoint hdisjS, hS1_card, hS2_card, Nat.sub_add_eq]
      dsimp only at hdown
      rw [hU_c, hR_c] at hdown
      dsimp only [GoodFiber, goodFiberSFP]
      rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hDcard,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
      have h12 := mul_le_mul hsh1 hsh2
        (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by norm_num))
        (Nat.cast_nonneg _)
      have h123 := mul_le_mul h12 hdown
        (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)))
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have h1234 := mul_le_mul_of_nonneg_right h123 (pow_nonneg (Nat.cast_nonneg N) d)
      have hN_pow : (N : ℝ) * (N : ℝ) ^ d = (N : ℝ) ^ (d + 1) := by rw [pow_succ]; ring
      have hL_eq : (1 / 8 : ℝ) * ((k₁ : ℝ) ^ (k₁ - 2) * (k₂ : ℝ) ^ (k₂ - 2) *
              ((N - k₁ - k₂ : ℕ) : ℝ) ^ (M - k₁ - k₂) * (N : ℝ) ^ (d + 1)) =
          ((k₁ : ℝ) ^ (k₁ - 2) / 2 * ((k₂ : ℝ) ^ (k₂ - 2) / 2)) *
              ((1 / 2 : ℝ) * (((N - k₁ - k₂ : ℕ) : ℝ) ^ (M - k₁ - k₂) * (N : ℝ))) * (N : ℝ) ^ d := by
        rw [← hN_pow]; ring
      rw [hL_eq]
      refine le_trans h1234 (le_of_eq ?_)
      simp only [mul_assoc]
    -- Disjointness of `PairIdx` across `(k₁, k₂) ∈ Icc a b × Icc a b`.
    have hDomain_ge :
        (1 / 8 : ℝ) * (Fcol.card : ℝ) *
          ∑ k₁ ∈ Finset.Icc a b, ∑ k₂ ∈ Finset.Icc a b, jointTreeProb N d k₁ k₂ ≤
        (Domain.card : ℝ) := by
      have hDom_sum : (Domain.card : ℝ) = ∑ idx ∈ PairIdx, ((GoodFiber idx.1 idx.2).card : ℝ) := by
        dsimp only [Domain]; rw [Finset.card_sigma, Nat.cast_sum]
      rw [hDom_sum]
      have hdisj1 : Set.PairwiseDisjoint (Finset.Icc a b : Set ℕ) (fun k₁ =>
          (Finset.Icc a b).biUnion (fun k₂ =>
            (A.powersetCard (k₁ - 1)).sigma (fun S₁' => (A \ S₁').powersetCard (k₂ - 1)))) := by
        intro x₁ hx₁ x₂ hx₂ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro idx h1 h2
        obtain ⟨_, _, h1s⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨_, _, h2s⟩ := Finset.mem_biUnion.mp h2
        have hc1 := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp h1s).1).2
        have hc2 := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp h2s).1).2
        have hx₁' := Finset.mem_Icc.mp hx₁
        have hx₂' := Finset.mem_Icc.mp hx₂
        exact hne (by omega)
      have hdisj2 : ∀ k₁ ∈ Finset.Icc a b, Set.PairwiseDisjoint (Finset.Icc a b : Set ℕ) (fun k₂ =>
          (A.powersetCard (k₁ - 1)).sigma (fun S₁' => (A \ S₁').powersetCard (k₂ - 1))) := by
        intro k₁ _ y₁ hy₁ y₂ hy₂ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro idx h1 h2
        have hc1 := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp h1).2).2
        have hc2 := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp h2).2).2
        have hy₁' := Finset.mem_Icc.mp hy₁
        have hy₂' := Finset.mem_Icc.mp hy₂
        exact hne (by omega)
      have hsum_split :
          ∑ idx ∈ PairIdx, ((GoodFiber idx.1 idx.2).card : ℝ) =
            ∑ k₁ ∈ Finset.Icc a b, ∑ k₂ ∈ Finset.Icc a b,
              ∑ idx ∈ (A.powersetCard (k₁ - 1)).sigma (fun S₁' => (A \ S₁').powersetCard (k₂ - 1)),
                ((GoodFiber idx.1 idx.2).card : ℝ) := by
        dsimp only [PairIdx]
        rw [Finset.sum_biUnion hdisj1]
        refine Finset.sum_congr rfl (fun k₁ hk₁ => Finset.sum_biUnion (hdisj2 k₁ hk₁))
      rw [hsum_split, Finset.mul_sum]
      refine Finset.sum_le_sum (fun k₁ hk₁ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun k₂ hk₂ => ?_)
      have hk₁' := Finset.mem_Icc.mp hk₁
      have hk₂' := Finset.mem_Icc.mp hk₂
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
            ((1 / 8 : ℝ) * ((k₁ : ℝ) ^ (k₁ - 2) * (k₂ : ℝ) ^ (k₂ - 2) *
              ((N - k₁ - k₂ : ℕ) : ℝ) ^ (M - k₁ - k₂) * (N : ℝ) ^ (d + 1))) ≤
          ∑ idx ∈ P12, ((GoodFiber idx.1 idx.2).card : ℝ) := by
        calc (P12.card : ℝ) * _
            = ∑ _idx ∈ P12, ((1 / 8 : ℝ) * ((k₁ : ℝ) ^ (k₁ - 2) * (k₂ : ℝ) ^ (k₂ - 2) *
                ((N - k₁ - k₂ : ℕ) : ℝ) ^ (M - k₁ - k₂) * (N : ℝ) ^ (d + 1))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ idx ∈ P12, ((GoodFiber idx.1 idx.2).card : ℝ) := by
              refine Finset.sum_le_sum (fun idx hidx => ?_)
              have hmemP : idx ∈ PairIdx := Finset.mem_biUnion.mpr ⟨k₁, hk₁,
                Finset.mem_biUnion.mpr ⟨k₂, hk₂, hidx⟩⟩
              have hc1 : idx.1.card + 1 = k₁ := by
                have := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hidx).1).2; omega
              have hc2 : idx.2.card + 1 = k₂ := by
                have := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hidx).2).2; omega
              have hfg := hfiber_ge idx hmemP
              dsimp only at hfg
              rwa [hc1, hc2] at hfg
      refine le_trans ?_ hinner_ge
      rw [hP12_card, card_Fcol_eq huv, Nat.cast_pow]
      unfold jointTreeProb
      push_cast
      have hpow_F : (N : ℝ) ^ (N - 1) = (N : ℝ) ^ (M - 2) * (N : ℝ) ^ (d + 1) := by
        rw [← pow_add]; congr 1; omega
      have hNpow_ne : (N : ℝ) ^ (M - 2) ≠ 0 := by positivity
      rw [hpow_F]
      field_simp [hNpow_ne]
      exact le_of_eq (by dsimp only [M]; ring)
    have hDom_le_r : (Domain.card : ℝ) ≤ (GoodFcol.card : ℝ) := by exact_mod_cast hDom_le_Good
    have h1 : (1 / 8 : ℝ) * ((1 / 128 : ℝ) * ((d : ℝ) / (N : ℝ)) ^ 2) ≤
        (1 / 8 : ℝ) * ∑ k₁ ∈ Finset.Icc a b, ∑ k₂ ∈ Finset.Icc a b, jointTreeProb N d k₁ k₂ :=
      mul_le_mul_of_nonneg_left hwin_sum (by norm_num)
    have h2 : (1 / 8 : ℝ) * ∑ k₁ ∈ Finset.Icc a b, ∑ k₂ ∈ Finset.Icc a b, jointTreeProb N d k₁ k₂ ≤
        (GoodFcol.card : ℝ) / (Fcol.card : ℝ) := by
      rw [le_div_iff₀ hFcol_pos]
      linarith
    linarith
  -- Step 3: Combine `hGood_prob` with `hper_good_f`.
  have hcard_total :
      (Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin w → Fin N) × (Fin K₂ → Fin N) =>
        p.1 u = p.1 v ∧ sfpDetects (d := d) (L := L) p.1 p.2.1 p.2.2 u v)).card =
      ∑ f ∈ Fcol, (Finset.univ.filter (fun p : (Fin w → Fin N) × (Fin K₂ → Fin N) =>
        sfpDetects (d := d) (L := L) f p.1 p.2 u v)).card := by
    rw [Finset.card_filter]
    have hprod : (Finset.univ : Finset ((Fin N → Fin N) × (Fin w → Fin N) × (Fin K₂ → Fin N))) =
        Finset.univ ×ˢ Finset.univ := Finset.univ_product_univ.symm
    rw [hprod, Finset.sum_product, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    by_cases hf : f u = f v
    · rw [Finset.card_filter]; simp only [hf, true_and, ↓reduceIte]
    · simp only [hf, false_and, ↓reduceIte, Finset.sum_const_zero]
  have hGood_sub : GoodFcol ⊆ Fcol := Finset.filter_subset _ _
  have hnum_ge :
      (GoodFcol.card : ℝ) * ((r₁ / (1 + r₁)) * (r₂ / (1 + r₂)) * (N : ℝ) ^ (w + K₂)) ≤
        ((Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin w → Fin N) × (Fin K₂ → Fin N) =>
          p.1 u = p.1 v ∧ sfpDetects (d := d) (L := L) p.1 p.2.1 p.2.2 u v)).card : ℝ) := by
    rw [hcard_total, Nat.cast_sum]
    calc (GoodFcol.card : ℝ) * ((r₁ / (1 + r₁)) * (r₂ / (1 + r₂)) * (N : ℝ) ^ (w + K₂))
        = ∑ _f ∈ GoodFcol, ((r₁ / (1 + r₁)) * (r₂ / (1 + r₂)) * (N : ℝ) ^ (w + K₂)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ GoodFcol, ((Finset.univ.filter (fun p : (Fin w → Fin N) × (Fin K₂ → Fin N) =>
            sfpDetects (d := d) (L := L) f p.1 p.2 u v)).card : ℝ) :=
          Finset.sum_le_sum hper_good_f
      _ ≤ ∑ f ∈ Fcol, ((Finset.univ.filter (fun p : (Fin w → Fin N) × (Fin K₂ → Fin N) =>
            sfpDetects (d := d) (L := L) f p.1 p.2 u v)).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hGood_sub (fun _ _ _ => Nat.cast_nonneg _)
  have hFcol_pos : (0 : ℝ) < (Fcol.card : ℝ) := by rw [card_Fcol_eq huv]; positivity
  have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ (w + K₂) := by positivity
  have hpGold_ge :
      ((GoodFcol.card : ℝ) / (Fcol.card : ℝ)) * ((r₁ / (1 + r₁)) * (r₂ / (1 + r₂))) ≤ pGold := by
    dsimp only [pGold]
    have hdiv := div_le_div_of_nonneg_right hnum_ge (mul_nonneg hFcol_pos.le hNpow_pos.le)
    refine le_trans (le_of_eq ?_) hdiv
    rw [← mul_assoc ((GoodFcol.card : ℝ)), mul_div_mul_right _ _ hNpow_pos.ne', mul_div_right_comm]
  have hhalf : (1 / 2048 : ℝ) * ((d : ℝ) / (N : ℝ)) ^ 2 ≤ (GoodFcol.card : ℝ) / (Fcol.card : ℝ) := by
    have : 0 ≤ ((d : ℝ) / (N : ℝ)) ^ 2 := by positivity
    linarith
  have hrr_nn : 0 ≤ (r₁ / (1 + r₁)) * (r₂ / (1 + r₂)) := by positivity
  calc (1 / 2048 : ℝ) * ((d : ℝ) / (N : ℝ)) ^ 2 * (r₁ / (1 + r₁)) * (r₂ / (1 + r₂))
      = ((1 / 2048 : ℝ) * ((d : ℝ) / (N : ℝ)) ^ 2) * ((r₁ / (1 + r₁)) * (r₂ / (1 + r₂))) := by ring
    _ ≤ ((GoodFcol.card : ℝ) / (Fcol.card : ℝ)) * ((r₁ / (1 + r₁)) * (r₂ / (1 + r₂))) :=
        mul_le_mul_of_nonneg_right hhalf hrr_nn
    _ ≤ pGold := hpGold_ge

/-! ### Theorem 5 (conjunct 4): `O(N^{3/2} / √w)` work-per-collision corollary -/

/-- **Theorem 5 (conjunct 4).** Finite-`N` `O(N^{3/2} / √w)` upper bound on `expWork / pGold`. -/
theorem sfp_expWork_div_pGold_le {N d L w K₂ : ℕ}
    (hw : 1 ≤ w) (hK₂ : 1 ≤ K₂) (hd_lo : 8 * N ≤ d ^ 2) (hd_hi : 4 * d ≤ N) (_hL : 6 * N ≤ d * L)
    (hN2 : 2 ≤ N)
    {pGold expWork : ℝ}
    (hpGold :
      let r₁ : ℝ := (w : ℝ) * (N : ℝ) / (8 * (d : ℝ) ^ 2)
      let r₂ : ℝ := (K₂ : ℝ) * (N : ℝ) / (8 * (d : ℝ) ^ 2)
      (1 / 2048 : ℝ) * ((d : ℝ) / (N : ℝ)) ^ 2 * (r₁ / (1 + r₁)) * (r₂ / (1 + r₂)) ≤ pGold)
    (hexpWork : expWork ≤ ((w : ℝ) + (K₂ : ℝ)) * ((N : ℝ) / (d : ℝ)) * (1 + 2 * (L : ℝ) / (d : ℝ)))
    (hd_wlo : w * N ≤ d ^ 2) (hd_whi : d ^ 2 ≤ 16 * w * N)
    (hK_lo : w ≤ K₂) (hK_hi : K₂ ≤ 4 * w) (hL_hi : d * L ≤ 24 * N) :
    expWork / pGold ≤ (10 ^ 7 : ℝ) * (N : ℝ) * Real.sqrt (N : ℝ) / Real.sqrt (w : ℝ) := by
  have hd1 : 1 ≤ d := by nlinarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  have hwpos : (0 : ℝ) < (w : ℝ) := by positivity
  have hKpos : (0 : ℝ) < (K₂ : ℝ) := by positivity
  set r₁ : ℝ := (w : ℝ) * (N : ℝ) / (8 * (d : ℝ) ^ 2)
  set r₂ : ℝ := (K₂ : ℝ) * (N : ℝ) / (8 * (d : ℝ) ^ 2)
  have hr₁_pos : 0 < r₁ := by dsimp only [r₁]; positivity
  have hr₂_pos : 0 < r₂ := by dsimp only [r₂]; positivity
  set lb : ℝ := (1 / 2048 : ℝ) * ((d : ℝ) / (N : ℝ)) ^ 2 * (r₁ / (1 + r₁)) * (r₂ / (1 + r₂))
  have hlb_pos : 0 < lb := by dsimp only [lb]; positivity
  have hpGold_pos : 0 < pGold := lt_of_lt_of_le hlb_pos hpGold
  set t : ℝ := (d : ℝ) ^ 2 / ((w : ℝ) * (N : ℝ))
  set k : ℝ := (K₂ : ℝ) / (w : ℝ)
  have ht_lo : 1 ≤ t := by
    dsimp only [t]; rw [one_le_div (by positivity)]; exact_mod_cast hd_wlo
  have ht_hi : t ≤ 16 := by
    dsimp only [t]; rw [div_le_iff₀ (by positivity)]
    have : (d : ℝ) ^ 2 ≤ 16 * (w : ℝ) * (N : ℝ) := by exact_mod_cast hd_whi
    linarith
  have hk_lo : 1 ≤ k := by
    dsimp only [k]; rw [one_le_div hwpos]; exact_mod_cast hK_lo
  have hk_hi : k ≤ 4 := by
    dsimp only [k]; rw [div_le_iff₀ hwpos]; exact_mod_cast hK_hi
  have h1_2L : 1 + 2 * (L : ℝ) / (d : ℝ) ≤ 7 := by
    have h1 : (d : ℝ) * (L : ℝ) ≤ 24 * (N : ℝ) := by exact_mod_cast hL_hi
    have h2 : 8 * (N : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast hd_lo
    have h3 : (L : ℝ) / (d : ℝ) ≤ 3 := by
      rw [div_le_iff₀ hdpos]
      have : (d : ℝ) * (L : ℝ) ≤ 3 * (d : ℝ) ^ 2 := by linarith
      nlinarith
    rw [mul_div_assoc]; linarith
  have hexp_le : expWork ≤ 7 * ((w : ℝ) + (K₂ : ℝ)) * ((N : ℝ) / (d : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left h1_2L (show (0 : ℝ) ≤ ((w : ℝ) + (K₂ : ℝ)) * ((N : ℝ) / (d : ℝ)) by positivity)
    linarith
  have hinv1 : (1 + r₁) / r₁ ≤ 9 * t := by
    have hrew : (1 + r₁) / r₁ = 1 + 8 * t := by
      dsimp only [r₁, t]; field_simp [hwpos.ne', hNpos.ne', hdpos.ne']; ring
    rw [hrew]; linarith
  have hinv2 : (1 + k) * ((1 + r₂) / r₂) ≤ 18 * t := by
    have hrew : (1 + r₂) / r₂ = 1 + 8 * t / k := by
      dsimp only [r₂, t, k]; field_simp [hwpos.ne', hKpos.ne', hNpos.ne', hdpos.ne']; ring
    rw [hrew]
    have hkpos : 0 < k := by linarith
    have hprod : (1 + k) * (1 + 8 * t / k) = (k + k ^ 2 + 8 * t + 8 * t * k) / k := by
      field_simp [hkpos.ne']; ring
    rw [hprod, div_le_iff₀ hkpos]
    nlinarith
  have hsqrt_t : Real.sqrt t ≤ 4 := by
    exact (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have hd_eq : (d : ℝ) = Real.sqrt t * (Real.sqrt (w : ℝ) * Real.sqrt (N : ℝ)) := by
    have hsq : (d : ℝ) ^ 2 = t * ((w : ℝ) * (N : ℝ)) := by
      dsimp only [t]; field_simp [hwpos.ne', hNpos.ne']
    rw [← Real.sqrt_sq hdpos.le, hsq, Real.sqrt_mul (by linarith), Real.sqrt_mul hwpos.le]
  have hdiv_le : expWork / pGold ≤ (7 * ((w : ℝ) + (K₂ : ℝ)) * ((N : ℝ) / (d : ℝ))) / lb := by
    calc expWork / pGold
        ≤ (7 * ((w : ℝ) + (K₂ : ℝ)) * ((N : ℝ) / (d : ℝ))) / pGold :=
          div_le_div_of_nonneg_right hexp_le hpGold_pos.le
      _ ≤ (7 * ((w : ℝ) + (K₂ : ℝ)) * ((N : ℝ) / (d : ℝ))) / lb :=
          div_le_div_of_nonneg_left (by positivity) hlb_pos hpGold
  refine le_trans hdiv_le ?_
  have hrhs_eq :
      (7 * ((w : ℝ) + (K₂ : ℝ)) * ((N : ℝ) / (d : ℝ))) / lb =
        (7 * 2048 : ℝ) * ((N : ℝ) / (d : ℝ)) ^ 3 * (w : ℝ) *
          ((1 + k) * ((1 + r₂) / r₂)) * ((1 + r₁) / r₁) := by
    have hwK : (w : ℝ) + (K₂ : ℝ) = (w : ℝ) * (1 + k) := by
      dsimp only [k]; field_simp [hwpos.ne']
    dsimp only [lb]
    rw [hwK]
    have h1r1 : 1 + r₁ ≠ 0 := by linarith
    have h1r2 : 1 + r₂ ≠ 0 := by linarith
    field_simp [hNpos.ne', hdpos.ne', hr₁_pos.ne', hr₂_pos.ne', h1r1, h1r2]
  rw [hrhs_eq]
  have hprod_inv :
      ((1 + k) * ((1 + r₂) / r₂)) * ((1 + r₁) / r₁) ≤ (18 * t) * (9 * t) :=
    mul_le_mul hinv2 hinv1 (by positivity) (by positivity)
  have hstep1 :
      (7 * 2048 : ℝ) * ((N : ℝ) / (d : ℝ)) ^ 3 * (w : ℝ) *
        ((1 + k) * ((1 + r₂) / r₂)) * ((1 + r₁) / r₁) ≤
      (7 * 2048 : ℝ) * ((N : ℝ) / (d : ℝ)) ^ 3 * (w : ℝ) * ((18 * t) * (9 * t)) := by
    have hnn : 0 ≤ (7 * 2048 : ℝ) * ((N : ℝ) / (d : ℝ)) ^ 3 * (w : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hprod_inv hnn
    linarith
  refine le_trans hstep1 ?_
  have hcancel : ((N : ℝ) / (d : ℝ)) ^ 3 * (w : ℝ) * t ^ 2 = (d : ℝ) * (N : ℝ) / (w : ℝ) := by
    dsimp only [t]; field_simp [hNpos.ne', hdpos.ne', hwpos.ne']
  have hrew2 : (7 * 2048 : ℝ) * ((N : ℝ) / (d : ℝ)) ^ 3 * (w : ℝ) * ((18 * t) * (9 * t)) =
      (7 * 2048 * 162 : ℝ) * ((d : ℝ) * (N : ℝ) / (w : ℝ)) := by
    rw [← hcancel]; ring
  rw [hrew2, hd_eq]
  have hsqw : Real.sqrt (w : ℝ) / (w : ℝ) = 1 / Real.sqrt (w : ℝ) := by
    have hne : Real.sqrt (w : ℝ) ≠ 0 := by positivity
    rw [div_eq_div_iff hwpos.ne' hne, Real.mul_self_sqrt hwpos.le, one_mul]
  have hrew3 :
      Real.sqrt t * (Real.sqrt (w : ℝ) * Real.sqrt (N : ℝ)) * (N : ℝ) / (w : ℝ) =
        Real.sqrt t * ((N : ℝ) * Real.sqrt (N : ℝ) / Real.sqrt (w : ℝ)) := by
    calc Real.sqrt t * (Real.sqrt (w : ℝ) * Real.sqrt (N : ℝ)) * (N : ℝ) / (w : ℝ)
        = Real.sqrt t * ((Real.sqrt (w : ℝ) / (w : ℝ)) * ((N : ℝ) * Real.sqrt (N : ℝ))) := by ring
      _ = Real.sqrt t * ((1 / Real.sqrt (w : ℝ)) * ((N : ℝ) * Real.sqrt (N : ℝ))) := by rw [hsqw]
      _ = _ := by ring
  rw [hrew3]
  have hconst : (7 * 2048 * 162 : ℝ) * Real.sqrt t ≤ (10 ^ 7 : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hconst
    (show (0 : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) / Real.sqrt (w : ℝ) by positivity)
  calc (7 * 2048 * 162 : ℝ) * (Real.sqrt t * ((N : ℝ) * Real.sqrt (N : ℝ) / Real.sqrt (w : ℝ)))
      = (7 * 2048 * 162 : ℝ) * Real.sqrt t * ((N : ℝ) * Real.sqrt (N : ℝ) / Real.sqrt (w : ℝ)) := by ring
    _ ≤ (10 ^ 7 : ℝ) * ((N : ℝ) * Real.sqrt (N : ℝ) / Real.sqrt (w : ℝ)) := hmul
    _ = (10 ^ 7 : ℝ) * (N : ℝ) * Real.sqrt (N : ℝ) / Real.sqrt (w : ℝ) := by ring

end
end VowParallelCollision
