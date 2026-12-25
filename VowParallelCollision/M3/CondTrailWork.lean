/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import VowParallelCollision.Defs
public import VowParallelCollision.M1.DPAncestorTrees
public import VowParallelCollision.M2.CycleTrappingExact
public import VowParallelCollision.M2.ParallelDPBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional Trail Work and SFP Upper Bound on `Fcol`

Proves:
- `condExpect_trailLen_Fcol_le`: conditional on `f u = f v` (`u ≠ v`, `u, v ∉ D`,
  `8 * N ≤ d^2`, `4 * d ≤ N`, `1 ≤ L`), `E[trailLen d f L x | f u = f v] ≤ (N / d) * (1 + 2 L / d)`
  (also reusable for M4 Theorem 9).
- Theorem 5 (conjunct 3): `sfp_cond_expWork_le`.
- Theorem 5 (conjunct 2): `sfp_pGold_upper_bound` (`pGold ≤ 2 w (w + 2 K₂) / d^2`).
-/

@[expose] public section

namespace VowParallelCollision

open scoped BigOperators Classical
noncomputable section

/-! ### Part 1: Conditional fiber counts on `Fcol` and `condExpect_trailLen_Fcol_le` -/

/-- If `S ⊆ Fin N` does not contain both `u` and `v`, at most `N^(N - 1 - |S|)` maps in `Fcol`
match any prescribed restriction `g₀ : ↥S → Fin N`. -/
lemma card_Fcol_agree_on_subset_le {N : ℕ} {u v : Fin N} (huv : u ≠ v)
    (S : Finset (Fin N)) (hnotboth : ¬ (u ∈ S ∧ v ∈ S)) (g₀ : ↥S → Fin N) :
    ((Finset.univ.filter (fun f : Fin N → Fin N => f u = f v)).filter
      (fun f => ∀ z : ↥S, f z.1 = g₀ z)).card ≤ N ^ (N - 1 - S.card) := by
  let F := (Finset.univ.filter (fun f : Fin N → Fin N => f u = f v)).filter
    (fun f => ∀ z : ↥S, f z.1 = g₀ z)
  by_cases huS : u ∉ S
  · let T : Finset (Fin N) := (Finset.univ \ S).erase u
    have hu_in : u ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huS⟩
    have hTcard : T.card = N - 1 - S.card := by
      rw [Finset.card_erase_of_mem hu_in, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_fin]
      omega
    let res : ↥F → (↥T → Fin N) := fun f x => f.1 x.1
    have hres_inj : Function.Injective res := by
      intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq
      have hf₁' := Finset.mem_filter.mp hf₁
      have hf₂' := Finset.mem_filter.mp hf₂
      have hf₁uv : f₁ u = f₁ v := (Finset.mem_filter.mp hf₁'.1).2
      have hf₂uv : f₂ u = f₂ v := (Finset.mem_filter.mp hf₂'.1).2
      have hne_u : ∀ x : Fin N, x ≠ u → f₁ x = f₂ x := by
        intro x hxu
        by_cases hxS : x ∈ S
        · exact (hf₁'.2 ⟨x, hxS⟩).trans (hf₂'.2 ⟨x, hxS⟩).symm
        · have hxT : x ∈ T := Finset.mem_erase.mpr ⟨hxu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩⟩
          exact congrFun heq ⟨x, hxT⟩
      apply Subtype.ext
      funext x
      dsimp only
      by_cases hxu : x = u
      · subst hxu
        rw [hf₁uv, hf₂uv]
        exact hne_u v huv.symm
      · exact hne_u x hxu
    have hle := Fintype.card_le_of_injective res hres_inj
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hTcard] at hle
    exact hle
  · push Not at huS
    have hvS : v ∉ S := fun hv => hnotboth ⟨huS, hv⟩
    let T : Finset (Fin N) := (Finset.univ \ S).erase v
    have hv_in : v ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩
    have hTcard : T.card = N - 1 - S.card := by
      rw [Finset.card_erase_of_mem hv_in, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_fin]
      omega
    let res : ↥F → (↥T → Fin N) := fun f x => f.1 x.1
    have hres_inj : Function.Injective res := by
      intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq
      have hf₁' := Finset.mem_filter.mp hf₁
      have hf₂' := Finset.mem_filter.mp hf₂
      have hf₁uv : f₁ u = f₁ v := (Finset.mem_filter.mp hf₁'.1).2
      have hf₂uv : f₂ u = f₂ v := (Finset.mem_filter.mp hf₂'.1).2
      have hne_v : ∀ x : Fin N, x ≠ v → f₁ x = f₂ x := by
        intro x hxv
        by_cases hxS : x ∈ S
        · exact (hf₁'.2 ⟨x, hxS⟩).trans (hf₂'.2 ⟨x, hxS⟩).symm
        · have hxT : x ∈ T := Finset.mem_erase.mpr ⟨hxv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩⟩
          exact congrFun heq ⟨x, hxT⟩
      apply Subtype.ext
      funext x
      dsimp only
      by_cases hxv : x = v
      · subst hxv
        rw [← hf₁uv, ← hf₂uv]
        exact hne_v u huv
      · exact hne_v x hxv
    have hle := Fintype.card_le_of_injective res hres_inj
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hTcard] at hle
    exact hle

/-- Geometric partial sum bound `∑_{i < n} (1 - d/N)^i ≤ N / d`. -/
lemma geom_sum_one_sub_le {N d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ N) (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 - (d : ℝ) / (N : ℝ)) ^ i ≤ (N : ℝ) / (d : ℝ) := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  set r : ℝ := 1 - (d : ℝ) / (N : ℝ)
  have hr0 : 0 ≤ r := by
    dsimp only [r]; rw [sub_nonneg, div_le_one hNpos]; exact_mod_cast hdN
  have h1mr : 1 - r = (d : ℝ) / (N : ℝ) := by dsimp only [r]; ring
  have h1mr_pos : 0 < 1 - r := by rw [h1mr]; positivity
  have hgeom : (∑ i ∈ Finset.range n, r ^ i) * (1 - r) = 1 - r ^ n := by
    have := geom_sum_mul r n
    linarith
  have hle1 : (∑ i ∈ Finset.range n, r ^ i) * (1 - r) ≤ 1 := by
    rw [hgeom]; linarith [pow_nonneg hr0 n]
  calc ∑ i ∈ Finset.range n, r ^ i
      ≤ 1 / (1 - r) := (le_div_iff₀ h1mr_pos).mpr hle1
    _ = (N : ℝ) / (d : ℝ) := by rw [h1mr]; field_simp [hdpos.ne', hNpos.ne']

/-- Case 1 bound on `Fcol × Fin N`: walks staying non-DP for `t` steps with `t + 1` distinct
vertices have conditional probability at most `(1 - d / N)^t`. -/
private lemma prob_Fcol_distinct_nonDP_le {N d t : ℕ} (hdN : d ≤ N) {u v : Fin N} (huv : u ≠ v) :
    let Fcol := Finset.univ.filter (fun f : Fin N → Fin N => f u = f v)
    ((Finset.univ.filter (fun p : (Fin N → Fin N) × Fin N =>
      p.1 u = p.1 v ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ t → d ≤ (p.1^[k] p.2).val) ∧
      Function.Injective (fun i : Fin (t + 1) => p.1^[i.val] p.2))).card : ℝ) /
      ((Fcol.card : ℝ) * (N : ℝ)) ≤ (1 - (d : ℝ) / (N : ℝ)) ^ t := by
  intro Fcol
  have hN2 : 2 ≤ N := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩ |>.trans_eq (Fintype.card_fin N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [card_Fcol_eq huv, Nat.cast_pow]
  by_cases htN : t < N
  · let U := {z : Fin N // d ≤ z.val}
    have hUcard : Fintype.card U = N - d := by
      rw [Fintype.card_subtype]; exact card_nonDP_fin hdN
    have hsplit :
        (Finset.univ.filter (fun p : (Fin N → Fin N) × Fin N =>
          p.1 u = p.1 v ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ t → d ≤ (p.1^[k] p.2).val) ∧
          Function.Injective (fun i : Fin (t + 1) => p.1^[i.val] p.2))).card =
        ∑ x : Fin N, (Finset.univ.filter (fun f : Fin N → Fin N =>
          f u = f v ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ t → d ≤ (f^[k] x).val) ∧
          Function.Injective (fun i : Fin (t + 1) => f^[i.val] x))).card := by
      rw [Finset.card_filter]
      have hprod : (Finset.univ : Finset ((Fin N → Fin N) × Fin N)) = Finset.univ ×ˢ Finset.univ :=
        Finset.univ_product_univ.symm
      rw [hprod, Finset.sum_product_right]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.card_filter]
    have hper_x : ∀ x : Fin N,
        (Finset.univ.filter (fun f : Fin N → Fin N =>
          f u = f v ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ t → d ≤ (f^[k] x).val) ∧
          Function.Injective (fun i : Fin (t + 1) => f^[i.val] x))).card ≤
          (N - d) ^ t * N ^ (N - 1 - t) := by
      intro x
      let G := Finset.univ.filter (fun f : Fin N → Fin N =>
        f u = f v ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ t → d ≤ (f^[k] x).val) ∧
        Function.Injective (fun i : Fin (t + 1) => f^[i.val] x))
      let fib (y : Fin t → U) : Finset (Fin N → Fin N) :=
        G.filter (fun f => ∀ i : Fin t, f^[i.val + 1] x = (y i).1)
      have hcov : G ⊆ Finset.univ.biUnion fib := by
        intro f hf
        have hf' := (Finset.mem_filter.mp hf).2
        refine Finset.mem_biUnion.mpr ⟨fun i =>
          ⟨f^[i.val + 1] x, hf'.2.1 (i.val + 1) (by omega) (by omega)⟩,
          Finset.mem_univ _, Finset.mem_filter.mpr ⟨hf, fun _ => rfl⟩⟩
      have hfib_le : ∀ y : Fin t → U, (fib y).card ≤ N ^ (N - 1 - t) := by
        intro y
        by_cases hne : (fib y).Nonempty
        · obtain ⟨f₀, hf₀⟩ := hne
          have hf₀G := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2
          have hf₀y : ∀ i : Fin t, f₀^[i.val + 1] x = (y i).1 := (Finset.mem_filter.mp hf₀).2
          have hinj : Function.Injective (fun i : Fin (t + 1) => f₀^[i.val] x) := hf₀G.2.2
          have hinj_t : Function.Injective (fun i : Fin t => f₀^[i.val] x) := by
            intro a b hab
            have h := @hinj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hab
            exact Fin.ext (by simpa using congrArg Fin.val h)
          let S : Finset (Fin N) := Finset.univ.image (fun i : Fin t => f₀^[i.val] x)
          have hScard : S.card = t := by
            rw [Finset.card_image_of_injective _ hinj_t, Finset.card_univ, Fintype.card_fin]
          have hnotboth : ¬ (u ∈ S ∧ v ∈ S) := by
            rintro ⟨huS, hvS⟩
            obtain ⟨a, _, ha⟩ := Finset.mem_image.mp huS
            obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hvS
            have hab : a.val ≠ b.val := by
              intro h; apply huv; rw [← ha, ← hb, h]
            have hnext : f₀^[a.val + 1] x = f₀^[b.val + 1] x := by
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ha, hb, hf₀G.1]
            have heq := @hinj ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩ hnext
            have hval : a.val + 1 = b.val + 1 := congrArg Fin.val heq
            omega
          have hsub : fib y ⊆ Fcol.filter (fun f => ∀ z : ↥S, f z.1 = f₀ z.1) := by
            intro f hf
            have hfG := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
            have hfy : ∀ i : Fin t, f^[i.val + 1] x = (y i).1 := (Finset.mem_filter.mp hf).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfG.1⟩, fun z => ?_⟩
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp z.2
            have hiter : f^[i.val] x = f₀^[i.val] x := by
              cases h0 : i.val with
              | zero => simp
              | succ m =>
                have hm : m < t := by omega
                exact (hfy ⟨m, hm⟩).trans (hf₀y ⟨m, hm⟩).symm
            calc f z.1 = f (f₀^[i.val] x) := by rw [← hi]
              _ = f (f^[i.val] x) := by rw [hiter]
              _ = f^[i.val + 1] x := (Function.iterate_succ_apply' f i.val x).symm
              _ = (y i).1 := hfy i
              _ = f₀^[i.val + 1] x := (hf₀y i).symm
              _ = f₀ (f₀^[i.val] x) := Function.iterate_succ_apply' f₀ i.val x
              _ = f₀ z.1 := by rw [hi]
          calc (fib y).card
              ≤ (Fcol.filter (fun f => ∀ z : ↥S, f z.1 = f₀ z.1)).card := Finset.card_le_card hsub
            _ ≤ N ^ (N - 1 - S.card) := card_Fcol_agree_on_subset_le huv S hnotboth (fun z => f₀ z.1)
            _ = N ^ (N - 1 - t) := by rw [hScard]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
          exact Nat.zero_le _
      calc G.card ≤ (Finset.univ.biUnion fib).card := Finset.card_le_card hcov
        _ ≤ ∑ y : Fin t → U, (fib y).card := Finset.card_biUnion_le
        _ ≤ ∑ _y : Fin t → U, N ^ (N - 1 - t) := Finset.sum_le_sum (fun y _ => hfib_le y)
        _ = (N - d) ^ t * N ^ (N - 1 - t) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun,
              Fintype.card_fin, hUcard]
    have htotal : (Finset.univ.filter (fun p : (Fin N → Fin N) × Fin N =>
          p.1 u = p.1 v ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ t → d ≤ (p.1^[k] p.2).val) ∧
          Function.Injective (fun i : Fin (t + 1) => p.1^[i.val] p.2))).card ≤
        N * ((N - d) ^ t * N ^ (N - 1 - t)) := by
      rw [hsplit]
      calc ∑ x : Fin N, _ ≤ ∑ _x : Fin N, ((N - d) ^ t * N ^ (N - 1 - t)) :=
            Finset.sum_le_sum (fun x _ => hper_x x)
        _ = N * ((N - d) ^ t * N ^ (N - 1 - t)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hreal : ((Finset.univ.filter (fun p : (Fin N → Fin N) × Fin N =>
          p.1 u = p.1 v ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ t → d ≤ (p.1^[k] p.2).val) ∧
          Function.Injective (fun i : Fin (t + 1) => p.1^[i.val] p.2))).card : ℝ) ≤
        (N : ℝ) * (((N - d : ℕ) : ℝ) ^ t * (N : ℝ) ^ (N - 1 - t)) := by
      exact_mod_cast htotal
    refine le_trans (div_le_div_of_nonneg_right hreal (by positivity)) ?_
    have hsub : 1 - (d : ℝ) / (N : ℝ) = ((N - d : ℕ) : ℝ) / (N : ℝ) := by
      rw [Nat.cast_sub hdN]; field_simp [hNpos.ne']
    rw [hsub, div_pow]
    have hpow : (N : ℝ) ^ (N - 1) = (N : ℝ) ^ t * (N : ℝ) ^ (N - 1 - t) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    field_simp [hNpos.ne']
    exact le_rfl
  · have hzero : (Finset.univ.filter (fun p : (Fin N → Fin N) × Fin N =>
          p.1 u = p.1 v ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ t → d ≤ (p.1^[k] p.2).val) ∧
          Function.Injective (fun i : Fin (t + 1) => p.1^[i.val] p.2))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hinj := (Finset.mem_filter.mp hp).2.2.2
      have hle := Fintype.card_le_of_injective _ hinj
      rw [Fintype.card_fin, Fintype.card_fin] at hle
      omega
    rw [hzero, Nat.cast_zero, zero_div]
    have hdle : (d : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hdN)
    exact pow_nonneg (by linarith) t

/-- First-repeat witness sets `repeatTupleSet N d k` for Subcase 2a. -/
private def repeatTupleSet (N d k : ℕ) : Finset (Fin (k + 1) → Fin N) :=
  Finset.univ.filter (fun w =>
    Function.Injective (fun i : Fin k => w ⟨i.val, by omega⟩) ∧
    (∀ i : Fin k, d ≤ (w ⟨i.val + 1, by omega⟩).val) ∧
    (∃ r : Fin k, w ⟨k, Nat.lt_succ_self k⟩ = w ⟨r.val, by omega⟩))

private lemma isTrapped_of_repeatTuple {N d k : ℕ} (hk : 1 ≤ k) {w : Fin (k + 1) → Fin N}
    (hw : w ∈ repeatTupleSet N d k) {f : Fin N → Fin N}
    (hf : ∀ i : Fin k, f (w ⟨i.val, by omega⟩) = w ⟨i.val + 1, by omega⟩) :
    isTrapped d f (w ⟨0, by omega⟩) := by
  have hw' := (Finset.mem_filter.mp hw).2
  obtain ⟨r, hr⟩ := hw'.2.2
  have hiter : ∀ i : ℕ, (hi : i ≤ k) → f^[i] (w ⟨0, by omega⟩) = w ⟨i, by omega⟩ := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega)]
      exact hf ⟨i, by omega⟩
  have hcycle : ∀ t : ℕ, r.val ≤ t → ∃ j : Fin k, r.val ≤ j.val ∧ f^[t] (w ⟨0, by omega⟩) = w ⟨j.val, by omega⟩ := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro hrt
      by_cases htk : t < k
      · exact ⟨⟨t, htk⟩, hrt, hiter t (by omega)⟩
      · have hkt : k ≤ t := Nat.not_lt.mp htk
        have hlt : t - k + r.val < t := by omega
        obtain ⟨j, hrj, hj⟩ := ih (t - k + r.val) hlt (by omega)
        refine ⟨j, hrj, ?_⟩
        have hsplit : t = (t - k) + k := by omega
        conv_lhs => rw [hsplit]
        rw [Function.iterate_add_apply, hiter k le_rfl, hr, ← hiter r.val (by omega),
          ← Function.iterate_add_apply]
        exact hj
  intro t ht1
  by_cases htr : t < r.val
  · rw [hiter t (by omega)]
    have ht1' : t - 1 + 1 = t := by omega
    simpa [ht1'] using hw'.2.1 ⟨t - 1, by omega⟩
  · obtain ⟨j, hrj, hj⟩ := hcycle t (Nat.not_lt.mp htr)
    rw [hj]
    by_cases hj0 : j.val = 0
    · have hr0 : r.val = 0 := by omega
      have heq0 : w ⟨j.val, by omega⟩ = w ⟨k, Nat.lt_succ_self k⟩ := by
        rw [hr]; congr 1; ext; dsimp; omega
      rw [heq0]
      have := hw'.2.1 ⟨k - 1, by omega⟩
      have hk1 : k - 1 + 1 = k := by omega
      simpa [hk1] using this
    · have := hw'.2.1 ⟨j.val - 1, by omega⟩
      have hj1 : j.val - 1 + 1 = j.val := by omega
      simpa [hj1] using this

/-- Subcase 2a bound on `Fcol × Fin N`: walks hitting a non-DP repeat whose distinct prefix
does not contain both `u` and `v` have conditional probability `≤ pTrapFormula N d ≤ N / d^2`. -/
private lemma prob_Fcol_repeat_notBoth_le {N d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ N)
    {u v : Fin N} (huv : u ≠ v) :
    let Fcol := Finset.univ.filter (fun f : Fin N → Fin N => f u = f v)
    ((Finset.univ.filter (fun p : (Fin N → Fin N) × Fin N =>
      p.1 u = p.1 v ∧
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ N - 1 ∧
        Function.Injective (fun i : Fin k => p.1^[i.val] p.2) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ k → d ≤ (p.1^[j] p.2).val) ∧
        (∃ r : Fin k, p.1^[k] p.2 = p.1^[r.val] p.2) ∧
        ¬ (u ∈ Finset.univ.image (fun i : Fin k => p.1^[i.val] p.2) ∧
           v ∈ Finset.univ.image (fun i : Fin k => p.1^[i.val] p.2)))).card : ℝ) /
      ((Fcol.card : ℝ) * (N : ℝ)) ≤ (N : ℝ) / (d : ℝ) ^ 2 := by
  intro Fcol
  have hN2 : 2 ≤ N := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩ |>.trans_eq (Fintype.card_fin N)
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  -- Step 1: Bound `∑_{k=1}^{N-1} |repeatTupleSet N d k| / N^(k+1) ≤ pTrapFormula N d`.
  have hsum_trap :
      ∑ k ∈ Finset.Icc 1 (N - 1), ((repeatTupleSet N d k).card : ℝ) / (N : ℝ) ^ (k + 1) ≤
        pTrapFormula N d := by
    rw [← unifProb_isTrapped_eq_pTrapFormula N d hN1 hdN]
    unfold unifProb
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
    let Trap := Finset.univ.filter (fun p : (Fin N → Fin N) × Fin N => isTrapped d p.1 p.2)
    let piece (k : ℕ) (w : Fin (k + 1) → Fin N) : Finset ((Fin N → Fin N) × Fin N) :=
      (Finset.univ.filter (fun f : Fin N → Fin N =>
        ∀ i : Fin k, f (w ⟨i.val, by omega⟩) = w ⟨i.val + 1, by omega⟩)).image
        (fun f => (f, w ⟨0, Nat.zero_lt_succ k⟩))
    have hpiece_card : ∀ k ∈ Finset.Icc 1 (N - 1), ∀ w ∈ repeatTupleSet N d k,
        (piece k w).card = N ^ (N - k) := by
      intro k hk w hw
      have hw' := (Finset.mem_filter.mp hw).2
      have hinj_w : Function.Injective (fun i : Fin k => w ⟨i.val, by omega⟩) := hw'.1
      have himg : (piece k w).card =
          (Finset.univ.filter (fun f : Fin N → Fin N =>
            ∀ i : Fin k, f (w ⟨i.val, by omega⟩) = w ⟨i.val + 1, by omega⟩)).card := by
        apply Finset.card_image_of_injective
        intro f₁ f₂ heq; exact (Prod.mk.inj heq).1
      rw [himg]
      let S : Finset (Fin N) := Finset.univ.image (fun i : Fin k => w ⟨i.val, by omega⟩)
      have hScard : S.card = k := by
        rw [Finset.card_image_of_injective _ hinj_w, Finset.card_univ, Fintype.card_fin]
      let g₀ : ↥S → Fin N := fun z =>
        let i := Classical.choose (Finset.mem_image.mp z.2)
        w ⟨i.val + 1, by omega⟩
      have hg₀ : ∀ i : Fin k, g₀ ⟨w ⟨i.val, by omega⟩,
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ = w ⟨i.val + 1, by omega⟩ := by
        intro i
        dsimp only [g₀]
        have hspec := (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩ : w ⟨i.val, by omega⟩ ∈ S))).2
        have heq_i : Classical.choose (Finset.mem_image.mp
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩ : w ⟨i.val, by omega⟩ ∈ S)) = i :=
          hinj_w hspec
        congr 1; apply Fin.ext; dsimp; exact congrArg (fun j : Fin k => j.val + 1) heq_i
      let e : {f : Fin N → Fin N // f ∈ Finset.univ.filter (fun f : Fin N → Fin N =>
          ∀ i : Fin k, f (w ⟨i.val, by omega⟩) = w ⟨i.val + 1, by omega⟩)} ≃
          (↥(Finset.univ \ S) → Fin N) :=
        { toFun := fun f z => f.1 z.1
          invFun := fun h =>
            ⟨fun z => if hz : z ∈ S then g₀ ⟨z, hz⟩
              else h ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩⟩, by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
              have hmem : w ⟨i.val, by omega⟩ ∈ S :=
                Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
              simp [hmem, hg₀ i]⟩
          left_inv := fun ⟨f, hf⟩ => by
            apply Subtype.ext; funext z; dsimp only
            by_cases hz : z ∈ S
            · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
              simp only [hz, dite_true]
              have hEq : (⟨z, hz⟩ : ↥S) = ⟨w ⟨i.val, by omega⟩,
                  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ := Subtype.ext hi.symm
              rw [hEq, hg₀ i, ← hi]
              exact ((Finset.mem_filter.mp hf).2 i).symm
            · simp [hz]
          right_inv := fun h => by
            funext ⟨z, hz⟩
            have hzn : z ∉ S := (Finset.mem_sdiff.mp hz).2
            simp [hzn] }
      have hc := Fintype.card_congr e
      rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
        Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
        hScard] at hc
      exact hc
    let P_all := (Finset.Icc 1 (N - 1)).sigma (fun k => repeatTupleSet N d k)
    have hdisj : Set.PairwiseDisjoint (P_all : Set (Σ k : ℕ, Fin (k + 1) → Fin N))
        (fun q => piece q.1 q.2) := by
      intro q₁ hq₁ q₂ hq₂ hne
      show Disjoint (piece q₁.1 q₁.2) (piece q₂.1 q₂.2)
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨hk₁, hw₁⟩ := Finset.mem_sigma.mp hq₁
      obtain ⟨hk₂, hw₂⟩ := Finset.mem_sigma.mp hq₂
      obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨f₂, hf₂, hpeq⟩ := Finset.mem_image.mp hp₂
      have hf12 : f₂ = f₁ := (Prod.mk.inj hpeq).1
      subst hf12
      have hx12 : q₂.2 ⟨0, Nat.zero_lt_succ _⟩ = q₁.2 ⟨0, Nat.zero_lt_succ _⟩ := (Prod.mk.inj hpeq).2
      have hiter₁ : ∀ i : ℕ, (hi : i ≤ q₁.1) → f₂^[i] (q₁.2 ⟨0, Nat.zero_lt_succ _⟩) = q₁.2 ⟨i, by omega⟩ := by
        intro i; induction i with
        | zero => intro _; rfl
        | succ i ih =>
          intro hi; rw [Function.iterate_succ_apply', ih (by omega)]
          exact (Finset.mem_filter.mp hf₁).2 ⟨i, by omega⟩
      have hiter₂ : ∀ i : ℕ, (hi : i ≤ q₂.1) → f₂^[i] (q₁.2 ⟨0, Nat.zero_lt_succ _⟩) = q₂.2 ⟨i, by omega⟩ := by
        intro i; induction i with
        | zero => intro _; exact hx12.symm
        | succ i ih =>
          intro hi; rw [Function.iterate_succ_apply', ih (by omega)]
          exact (Finset.mem_filter.mp hf₂).2 ⟨i, by omega⟩
      have hk_eq : q₁.1 = q₂.1 := by
        rcases lt_trichotomy q₁.1 q₂.1 with hlt | heq | hgt
        · exfalso
          obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hw₁).2.2.2
          have h1 := hiter₁ q₁.1 le_rfl
          have h2 := hiter₁ r.val (by omega)
          have h3 := hiter₂ q₁.1 (by omega)
          have h4 := hiter₂ r.val (by omega)
          have heq' : q₂.2 ⟨q₁.1, by omega⟩ = q₂.2 ⟨r.val, by omega⟩ := by
            rw [← h3, ← h4, h1, h2, hr]
          have hinj2 := (Finset.mem_filter.mp hw₂).2.1
          have := @hinj2 ⟨q₁.1, hlt⟩ ⟨r.val, by omega⟩ heq'
          have hval := congrArg Fin.val this
          dsimp at hval; omega
        · exact heq
        · exfalso
          obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hw₂).2.2.2
          have h1 := hiter₂ q₂.1 le_rfl
          have h2 := hiter₂ r.val (by omega)
          have h3 := hiter₁ q₂.1 (by omega)
          have h4 := hiter₁ r.val (by omega)
          have heq' : q₁.2 ⟨q₂.1, by omega⟩ = q₁.2 ⟨r.val, by omega⟩ := by
            rw [← h3, ← h4, h1, h2, hr]
          have hinj1 := (Finset.mem_filter.mp hw₁).2.1
          have := @hinj1 ⟨q₂.1, hgt⟩ ⟨r.val, by omega⟩ heq'
          have hval := congrArg Fin.val this
          dsimp at hval; omega
      apply hne
      cases q₁ with
      | mk k₁ w₁ =>
        cases q₂ with
        | mk k₂ w₂ =>
          dsimp only at hk_eq hiter₁ hiter₂
          subst hk_eq
          congr 1
          funext i
          have hi := i.isLt
          exact (hiter₁ i.val (by omega)).symm.trans (hiter₂ i.val (by omega))
    have hsub : P_all.biUnion (fun q => piece q.1 q.2) ⊆ Trap := by
      intro p hp
      obtain ⟨q, hq, hpq⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hk, hw⟩ := Finset.mem_sigma.mp hq
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hpq
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact isTrapped_of_repeatTuple (Finset.mem_Icc.mp hk).1 hw (Finset.mem_filter.mp hf).2
    have hcard_le : ∑ k ∈ Finset.Icc 1 (N - 1), (repeatTupleSet N d k).card * N ^ (N - k) ≤ Trap.card := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_biUnion hdisj, Finset.sum_sigma] at h1
      refine le_trans (le_of_eq ?_) h1
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [Finset.sum_congr rfl (fun w hw => hpiece_card k hk w hw), Finset.sum_const, smul_eq_mul]
    have hcard_real : ∑ k ∈ Finset.Icc 1 (N - 1),
        ((repeatTupleSet N d k).card : ℝ) * (N : ℝ) ^ (N - k) ≤ (Trap.card : ℝ) := by
      exact_mod_cast hcard_le
    refine le_trans ?_ (div_le_div_of_nonneg_right hcard_real (by positivity))
    rw [Finset.sum_div]
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hkN : k ≤ N - 1 := (Finset.mem_Icc.mp hk).2
    have hpow : (N : ℝ) ^ N * (N : ℝ) = (N : ℝ) ^ (N - k) * (N : ℝ) ^ (k + 1) := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    rw [hpow]
    field_simp [hNpos.ne']
    exact le_rfl
  -- Step 2: Bound the Subcase 2a cardinality on `Fcol × Fin N`.
  let Sub2a := Finset.univ.filter (fun p : (Fin N → Fin N) × Fin N =>
    p.1 u = p.1 v ∧
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ N - 1 ∧
      Function.Injective (fun i : Fin k => p.1^[i.val] p.2) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → d ≤ (p.1^[j] p.2).val) ∧
      (∃ r : Fin k, p.1^[k] p.2 = p.1^[r.val] p.2) ∧
      ¬ (u ∈ Finset.univ.image (fun i : Fin k => p.1^[i.val] p.2) ∧
         v ∈ Finset.univ.image (fun i : Fin k => p.1^[i.val] p.2)))
  let pieceCol (k : ℕ) (w : Fin (k + 1) → Fin N) : Finset ((Fin N → Fin N) × Fin N) :=
    if ¬ (u ∈ Finset.univ.image (fun i : Fin k => w ⟨i.val, by omega⟩) ∧
          v ∈ Finset.univ.image (fun i : Fin k => w ⟨i.val, by omega⟩)) then
      (Fcol.filter (fun f : Fin N → Fin N =>
        ∀ i : Fin k, f (w ⟨i.val, by omega⟩) = w ⟨i.val + 1, by omega⟩)).image
        (fun f => (f, w ⟨0, Nat.zero_lt_succ k⟩))
    else ∅
  have hcov : Sub2a ⊆ ((Finset.Icc 1 (N - 1)).sigma (fun k => repeatTupleSet N d k)).biUnion
      (fun q => pieceCol q.1 q.2) := by
    intro ⟨f, x⟩ hp
    obtain ⟨hfuv, k, hk1, hkN, hinj, hnonDP, ⟨r, hr⟩, hnb⟩ := (Finset.mem_filter.mp hp).2
    let w : Fin (k + 1) → Fin N := fun i => f^[i.val] x
    have hw_mem : w ∈ repeatTupleSet N d k := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, ?_, ⟨r, hr⟩⟩
      intro i; exact hnonDP (i.val + 1) (by omega) (by omega)
    refine Finset.mem_biUnion.mpr ⟨⟨k, w⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkN⟩, hw_mem⟩, ?_⟩
    dsimp only [pieceCol]
    rw [ite_eq_left_iff.mpr (fun h => absurd hnb h)]
    refine Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfuv⟩, fun i => ?_⟩, ?_⟩
    · exact (Function.iterate_succ_apply' f i.val x).symm
    · rfl
  have hpieceCol_le : ∀ k ∈ Finset.Icc 1 (N - 1), ∀ w ∈ repeatTupleSet N d k,
      (pieceCol k w).card ≤ N ^ (N - 1 - k) := by
    intro k hk w hw
    dsimp only [pieceCol]
    by_cases hnb : ¬ (u ∈ Finset.univ.image (fun i : Fin k => w ⟨i.val, by omega⟩) ∧
                      v ∈ Finset.univ.image (fun i : Fin k => w ⟨i.val, by omega⟩))
    · rw [ite_eq_left_iff.mpr (fun h => absurd hnb h)]
      have hinj_w : Function.Injective (fun i : Fin k => w ⟨i.val, by omega⟩) :=
        (Finset.mem_filter.mp hw).2.1
      let S : Finset (Fin N) := Finset.univ.image (fun i : Fin k => w ⟨i.val, by omega⟩)
      have hScard : S.card = k := by
        rw [Finset.card_image_of_injective _ hinj_w, Finset.card_univ, Fintype.card_fin]
      let g₀ : ↥S → Fin N := fun z =>
        let i := Classical.choose (Finset.mem_image.mp z.2)
        w ⟨i.val + 1, by omega⟩
      have hg₀ : ∀ i : Fin k, g₀ ⟨w ⟨i.val, by omega⟩,
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ = w ⟨i.val + 1, by omega⟩ := by
        intro i
        dsimp only [g₀]
        have hspec := (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩ : w ⟨i.val, by omega⟩ ∈ S))).2
        have heq_i : Classical.choose (Finset.mem_image.mp
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩ : w ⟨i.val, by omega⟩ ∈ S)) = i :=
          hinj_w hspec
        congr 1; apply Fin.ext; dsimp; exact congrArg (fun j : Fin k => j.val + 1) heq_i
      have hcard_img : ((Fcol.filter (fun f : Fin N → Fin N =>
          ∀ i : Fin k, f (w ⟨i.val, by omega⟩) = w ⟨i.val + 1, by omega⟩)).image
          (fun f => (f, w ⟨0, Nat.zero_lt_succ k⟩))).card ≤
          (Fcol.filter (fun f : Fin N → Fin N => ∀ z : ↥S, f z.1 = g₀ z)).card := by
        refine le_trans Finset.card_image_le (Finset.card_le_card ?_)
        intro f hf
        obtain ⟨hfF, hfw⟩ := Finset.mem_filter.mp hf
        refine Finset.mem_filter.mpr ⟨hfF, fun z => ?_⟩
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp z.2
        have hEq : z = ⟨w ⟨i.val, by omega⟩, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ :=
          Subtype.ext hi.symm
        rw [hEq, hg₀ i]
        exact hfw i
      calc _ ≤ (Fcol.filter (fun f => ∀ z : ↥S, f z.1 = g₀ z)).card := hcard_img
        _ ≤ N ^ (N - 1 - S.card) := card_Fcol_agree_on_subset_le huv S hnb g₀
        _ = N ^ (N - 1 - k) := by rw [hScard]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hnb)]; simp
  have hSub2a_le : Sub2a.card ≤
      ∑ k ∈ Finset.Icc 1 (N - 1), (repeatTupleSet N d k).card * N ^ (N - 1 - k) := by
    calc Sub2a.card
        ≤ (((Finset.Icc 1 (N - 1)).sigma (fun k => repeatTupleSet N d k)).biUnion
            (fun q => pieceCol q.1 q.2)).card := Finset.card_le_card hcov
      _ ≤ ∑ q ∈ (Finset.Icc 1 (N - 1)).sigma (fun k => repeatTupleSet N d k),
            (pieceCol q.1 q.2).card := Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.Icc 1 (N - 1), ∑ w ∈ repeatTupleSet N d k, (pieceCol k w).card :=
            Finset.sum_sigma _ _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 (N - 1), ∑ _w ∈ repeatTupleSet N d k, N ^ (N - 1 - k) :=
            Finset.sum_le_sum (fun k hk => Finset.sum_le_sum (fun w hw => hpieceCol_le k hk w hw))
      _ = ∑ k ∈ Finset.Icc 1 (N - 1), (repeatTupleSet N d k).card * N ^ (N - 1 - k) := by
            refine Finset.sum_congr rfl (fun k _ => by rw [Finset.sum_const, smul_eq_mul])
  have hSub2a_real : (Sub2a.card : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 (N - 1), ((repeatTupleSet N d k).card : ℝ) * (N : ℝ) ^ (N - 1 - k) := by
    exact_mod_cast hSub2a_le
  rw [card_Fcol_eq huv, Nat.cast_pow]
  refine le_trans (div_le_div_of_nonneg_right hSub2a_real (by positivity)) ?_
  rw [Finset.sum_div]
  refine le_trans ?_ (le_trans hsum_trap (pTrapFormula_le_div_sq N d hd1 hdN))
  refine Finset.sum_le_sum (fun k hk => ?_)
  have hkN : k ≤ N - 1 := (Finset.mem_Icc.mp hk).2
  have hpow : (N : ℝ) ^ (N - 1) * (N : ℝ) = (N : ℝ) ^ (N - 1 - k) * (N : ℝ) ^ (k + 1) := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  rw [hpow]
  field_simp [hNpos.ne']
  exact le_rfl

/-- Subcase 2b (one ordered direction `u'` before `v'`): walks visiting `u'` at step `a < k - 1`
and `v'` at step `k - 1` with `k` distinct vertices and non-DP steps `1..k-1`. -/
private lemma prob_Fcol_ordered_uv_loop_le {N d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ N)
    {u v u' v' : Fin N} (huv : u ≠ v) (hpair : (u' = u ∧ v' = v) ∨ (u' = v ∧ v' = u)) :
    let Fcol := Finset.univ.filter (fun f : Fin N → Fin N => f u = f v)
    ((Finset.univ.filter (fun p : (Fin N → Fin N) × Fin N =>
      p.1 u = p.1 v ∧
      ∃ k : ℕ, 2 ≤ k ∧ k ≤ N ∧
        ∃ a : ℕ, a + 1 < k ∧
          Function.Injective (fun i : Fin k => p.1^[i.val] p.2) ∧
          (∀ j : ℕ, 1 ≤ j → j < k → d ≤ (p.1^[j] p.2).val) ∧
          p.1^[a] p.2 = u' ∧ p.1^[k - 1] p.2 = v')).card : ℝ) /
      ((Fcol.card : ℝ) * (N : ℝ)) ≤ 1 / ((d : ℝ) * (N : ℝ)) + 1 / (d : ℝ) ^ 2 := by
  intro Fcol
  have hN2 : 2 ≤ N := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩ |>.trans_eq (Fintype.card_fin N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  let E := Finset.univ.filter (fun p : (Fin N → Fin N) × Fin N =>
    p.1 u = p.1 v ∧
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ N ∧
      ∃ a : ℕ, a + 1 < k ∧
        Function.Injective (fun i : Fin k => p.1^[i.val] p.2) ∧
        (∀ j : ℕ, 1 ≤ j → j < k → d ≤ (p.1^[j] p.2).val) ∧
        p.1^[a] p.2 = u' ∧ p.1^[k - 1] p.2 = v')
  let W (k a : ℕ) : Finset (Fin k → Fin N) :=
    Finset.univ.filter (fun w =>
      Function.Injective w ∧
      (∀ j : Fin k, 1 ≤ j.val → d ≤ (w j).val) ∧
      (∀ h : a < k, w ⟨a, h⟩ = u') ∧
      (∀ h : k - 1 < k, w ⟨k - 1, h⟩ = v'))
  let piece (k : ℕ) (w : Fin k → Fin N) : Finset ((Fin N → Fin N) × Fin N) :=
    if hk : 2 ≤ k then
      (Fcol.filter (fun f : Fin N → Fin N =>
        ∀ i : Fin (k - 1), f (w ⟨i.val, by omega⟩) = w ⟨i.val + 1, by omega⟩)).image
        (fun f => (f, w ⟨0, by omega⟩))
    else ∅
  have hcov : E ⊆ ((Finset.Icc 2 N).sigma (fun k =>
      (Finset.range (k - 1)).biUnion (fun a => W k a))).biUnion (fun q => piece q.1 q.2) := by
    intro ⟨f, x⟩ hp
    obtain ⟨hfuv, k, hk2, hkN, a, hak, hinj, hnonDP, hau, hkv⟩ := (Finset.mem_filter.mp hp).2
    let w : Fin k → Fin N := fun i => f^[i.val] x
    have hw_mem : w ∈ W k a := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, ?_, ?_, ?_⟩
      · intro j hj; exact hnonDP j.val hj j.isLt
      · intro _; exact hau
      · intro _; exact hkv
    have ha_mem : a ∈ Finset.range (k - 1) := Finset.mem_range.mpr (by omega)
    refine Finset.mem_biUnion.mpr ⟨⟨k, w⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hk2, hkN⟩,
      Finset.mem_biUnion.mpr ⟨a, ha_mem, hw_mem⟩⟩, ?_⟩
    dsimp only [piece]
    simp only [hk2, ↓reduceDIte]
    refine Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfuv⟩, fun i => ?_⟩, ?_⟩
    · exact (Function.iterate_succ_apply' f i.val x).symm
    · rfl
  have hpiece_le : ∀ k ∈ Finset.Icc 2 N, ∀ a ∈ Finset.range (k - 1), ∀ w ∈ W k a,
      (piece k w).card ≤ N ^ (N - k) := by
    intro k hk a ha w hw
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    have ha_lt : a < k - 1 := Finset.mem_range.mp ha
    have hw' := (Finset.mem_filter.mp hw).2
    have hinj : Function.Injective w := hw'.1
    have hinj' : Function.Injective (fun i : Fin (k - 1) => w ⟨i.val, by omega⟩) := by
      intro i j hij
      have := hinj hij
      exact Fin.ext (by simpa using congrArg Fin.val this)
    let S : Finset (Fin N) := Finset.univ.image (fun i : Fin (k - 1) => w ⟨i.val, by omega⟩)
    have hScard : S.card = k - 1 := by
      rw [Finset.card_image_of_injective _ hinj', Finset.card_univ, Fintype.card_fin]
    have hv'_not : v' ∉ S := by
      intro hvS
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hvS
      have hkv : w ⟨k - 1, by omega⟩ = v' := hw'.2.2.2 (by omega)
      have := hinj (hi.trans hkv.symm)
      have hval := congrArg Fin.val this
      dsimp at hval; omega
    have hnotboth : ¬ (u ∈ S ∧ v ∈ S) := by
      rintro ⟨huS, hvS⟩
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hv'_not hvS
      · exact hv'_not huS
    let g₀ : ↥S → Fin N := fun z =>
      let i := Classical.choose (Finset.mem_image.mp z.2)
      w ⟨i.val + 1, by omega⟩
    have hg₀ : ∀ i : Fin (k - 1), g₀ ⟨w ⟨i.val, by omega⟩,
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ = w ⟨i.val + 1, by omega⟩ := by
      intro i
      dsimp only [g₀]
      have hspec := (Classical.choose_spec (Finset.mem_image.mp
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩ : w ⟨i.val, by omega⟩ ∈ S))).2
      have heq_i : Classical.choose (Finset.mem_image.mp
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩ : w ⟨i.val, by omega⟩ ∈ S)) = i :=
        hinj' hspec
      congr 1; apply Fin.ext; dsimp; exact congrArg (fun j : Fin (k - 1) => j.val + 1) heq_i
    dsimp only [piece]
    simp only [hk2, ↓reduceDIte]
    have hcard_img : ((Fcol.filter (fun f : Fin N → Fin N =>
        ∀ i : Fin (k - 1), f (w ⟨i.val, by omega⟩) = w ⟨i.val + 1, by omega⟩)).image
        (fun f => (f, w ⟨0, by omega⟩))).card ≤
        (Fcol.filter (fun f : Fin N → Fin N => ∀ z : ↥S, f z.1 = g₀ z)).card := by
      refine le_trans Finset.card_image_le (Finset.card_le_card ?_)
      intro f hf
      obtain ⟨hfF, hfw⟩ := Finset.mem_filter.mp hf
      refine Finset.mem_filter.mpr ⟨hfF, fun z => ?_⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp z.2
      have hEq : z = ⟨w ⟨i.val, by omega⟩, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ :=
        Subtype.ext hi.symm
      rw [hEq, hg₀ i]
      exact hfw i
    calc _ ≤ (Fcol.filter (fun f => ∀ z : ↥S, f z.1 = g₀ z)).card := hcard_img
      _ ≤ N ^ (N - 1 - S.card) := card_Fcol_agree_on_subset_le huv S hnotboth g₀
      _ = N ^ (N - k) := by rw [hScard]; congr 1; omega
  -- Bound `(W k a).card` for `a = 0` and for `1 ≤ a < k - 1`.
  have hW_card_zero : ∀ k : ℕ, 2 ≤ k → (W k 0).card ≤ (N - d) ^ (k - 2) := by
    intro k hk2
    let Free : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => 1 ≤ i.val ∧ i.val < k - 1)
    have hFcard : Free.card = k - 2 := by
      let e : ↥Free ≃ Fin (k - 2) :=
        { toFun := fun ⟨i, hi⟩ =>
            have h := (Finset.mem_filter.mp hi).2
            ⟨i.val - 1, by omega⟩
          invFun := fun j =>
            ⟨⟨j.val + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
          left_inv := fun ⟨i, hi⟩ => by
            have h := (Finset.mem_filter.mp hi).2
            apply Subtype.ext; ext; dsimp; omega
          right_inv := fun j => by ext; simp }
      have hc := Fintype.card_congr e
      simpa only [Fintype.card_coe, Fintype.card_fin] using hc
    let U := {z : Fin N // d ≤ z.val}
    have hUcard : Fintype.card U = N - d := by
      rw [Fintype.card_subtype]; exact card_nonDP_fin hdN
    let proj : ↥(W k 0) → (↥Free → U) := fun ⟨w, hw⟩ ⟨i, hi⟩ =>
      ⟨w i, (Finset.mem_filter.mp hw).2.2.1 i (Finset.mem_filter.mp hi).2.1⟩
    have hproj_inj : Function.Injective proj := by
      intro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
      apply Subtype.ext; funext i; dsimp only
      by_cases hi0 : i.val = 0
      · have h1 := (Finset.mem_filter.mp hw₁).2.2.2.1 (by omega)
        have h2 := (Finset.mem_filter.mp hw₂).2.2.2.1 (by omega)
        have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, h1, h2]
      · by_cases hik : i.val = k - 1
        · have h1 := (Finset.mem_filter.mp hw₁).2.2.2.2 (by omega)
          have h2 := (Finset.mem_filter.mp hw₂).2.2.2.2 (by omega)
          have hi_eq : i = ⟨k - 1, by omega⟩ := Fin.ext hik
          rw [hi_eq, h1, h2]
        · have hiF : i ∈ Free := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
          exact congrArg Subtype.val (congrFun heq ⟨i, hiF⟩)
    have hle := Fintype.card_le_of_injective proj hproj_inj
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, hFcard, hUcard] at hle
    exact hle
  have hW_card_pos : ∀ k a : ℕ, 3 ≤ k → 1 ≤ a → a + 1 < k →
      (W k a).card ≤ N * (N - d) ^ (k - 3) := by
    intro k a hk3 ha1 hak
    let Free : Finset (Fin k) :=
      Finset.univ.filter (fun i : Fin k => 1 ≤ i.val ∧ i.val < k - 1 ∧ i.val ≠ a)
    have hFcard : Free.card = k - 3 := by
      let Base : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => 1 ≤ i.val ∧ i.val < k - 1)
      have hBcard : Base.card = k - 2 := by
        let e : ↥Base ≃ Fin (k - 2) :=
          { toFun := fun ⟨i, hi⟩ =>
              have h := (Finset.mem_filter.mp hi).2
              ⟨i.val - 1, by omega⟩
            invFun := fun j =>
              ⟨⟨j.val + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
            left_inv := fun ⟨i, hi⟩ => by
              have h := (Finset.mem_filter.mp hi).2
              apply Subtype.ext; ext; dsimp; omega
            right_inv := fun j => by ext; simp }
        have hc := Fintype.card_congr e
        simpa only [Fintype.card_coe, Fintype.card_fin] using hc
      have haB : (⟨a, by omega⟩ : Fin k) ∈ Base :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      have hF_eq : Free = Base.erase ⟨a, by omega⟩ := by
        ext i; simp only [Free, Base, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
          true_and, ne_eq, Fin.ext_iff]
        tauto
      rw [hF_eq, Finset.card_erase_of_mem haB, hBcard]
      omega
    let U := {z : Fin N // d ≤ z.val}
    have hUcard : Fintype.card U = N - d := by
      rw [Fintype.card_subtype]; exact card_nonDP_fin hdN
    let proj : ↥(W k a) → Fin N × (↥Free → U) := fun ⟨w, hw⟩ =>
      (w ⟨0, by omega⟩,
       fun ⟨i, hi⟩ => ⟨w i, (Finset.mem_filter.mp hw).2.2.1 i (Finset.mem_filter.mp hi).2.1⟩)
    have hproj_inj : Function.Injective proj := by
      intro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
      have h0 : w₁ ⟨0, by omega⟩ = w₂ ⟨0, by omega⟩ := (Prod.mk.inj heq).1
      have hF := (Prod.mk.inj heq).2
      apply Subtype.ext; funext i; dsimp only
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [hi_eq]; exact h0
      · by_cases hia : i.val = a
        · have h1 := (Finset.mem_filter.mp hw₁).2.2.2.1 (by omega)
          have h2 := (Finset.mem_filter.mp hw₂).2.2.2.1 (by omega)
          have hi_eq : i = ⟨a, by omega⟩ := Fin.ext hia; rw [hi_eq, h1, h2]
        · by_cases hik : i.val = k - 1
          · have h1 := (Finset.mem_filter.mp hw₁).2.2.2.2 (by omega)
            have h2 := (Finset.mem_filter.mp hw₂).2.2.2.2 (by omega)
            have hi_eq : i = ⟨k - 1, by omega⟩ := Fin.ext hik; rw [hi_eq, h1, h2]
          · have hiF : i ∈ Free :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega, hia⟩
            exact congrArg Subtype.val (congrFun hF ⟨i, hiF⟩)
    have hle := Fintype.card_le_of_injective proj hproj_inj
    rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_coe, hFcard, hUcard] at hle
    exact hle
  -- Combine cardinalities over `k ∈ Icc 2 N` and `a ∈ range (k - 1)`.
  have hsum_biUnion_nat : ∀ (k : ℕ) (s : Finset ℕ) (t : ℕ → Finset (Fin k → Fin N))
      (g : (Fin k → Fin N) → ℕ), ∑ x ∈ s.biUnion t, g x ≤ ∑ a ∈ s, ∑ x ∈ t a, g x := by
    intro k s t g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hunion : ∑ x ∈ t a ∪ s.biUnion t, g x ≤ (∑ x ∈ t a, g x) + (∑ x ∈ s.biUnion t, g x) := by
        have := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := g)
        omega
      exact le_trans hunion (Nat.add_le_add_left ih _)
  have hE_le : E.card ≤
      ∑ k ∈ Finset.Icc 2 N, ∑ a ∈ Finset.range (k - 1), (W k a).card * N ^ (N - k) := by
    calc E.card
        ≤ (((Finset.Icc 2 N).sigma (fun k =>
            (Finset.range (k - 1)).biUnion (fun a => W k a))).biUnion
            (fun q => piece q.1 q.2)).card := Finset.card_le_card hcov
      _ ≤ ∑ q ∈ (Finset.Icc 2 N).sigma (fun k =>
            (Finset.range (k - 1)).biUnion (fun a => W k a)), (piece q.1 q.2).card :=
          Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.Icc 2 N, ∑ w ∈ (Finset.range (k - 1)).biUnion (fun a => W k a),
            (piece k w).card := Finset.sum_sigma _ _ _
      _ ≤ ∑ k ∈ Finset.Icc 2 N, ∑ a ∈ Finset.range (k - 1), ∑ w ∈ W k a, (piece k w).card := by
          refine Finset.sum_le_sum (fun k _ => hsum_biUnion_nat k _ _ _)
      _ ≤ ∑ k ∈ Finset.Icc 2 N, ∑ a ∈ Finset.range (k - 1), ∑ _w ∈ W k a, N ^ (N - k) := by
          refine Finset.sum_le_sum (fun k hk => Finset.sum_le_sum (fun a ha =>
            Finset.sum_le_sum (fun w hw => hpiece_le k hk a ha w hw)))
      _ = ∑ k ∈ Finset.Icc 2 N, ∑ a ∈ Finset.range (k - 1), (W k a).card * N ^ (N - k) := by
          refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun a _ => by
            rw [Finset.sum_const, smul_eq_mul]))
  have hE_split : E.card ≤
      (∑ k ∈ Finset.Icc 2 N, (N - d) ^ (k - 2) * N ^ (N - k)) +
      (∑ k ∈ Finset.Icc 3 N, ∑ _a ∈ Finset.Icc 1 (k - 2), N * (N - d) ^ (k - 3) * N ^ (N - k)) := by
    refine le_trans hE_le ?_
    have hsplit_a : ∀ k ∈ Finset.Icc 2 N,
        ∑ a ∈ Finset.range (k - 1), (W k a).card * N ^ (N - k) ≤
          (N - d) ^ (k - 2) * N ^ (N - k) +
          if 3 ≤ k then ∑ _a ∈ Finset.Icc 1 (k - 2), N * (N - d) ^ (k - 3) * N ^ (N - k) else 0 := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have h0mem : 0 ∈ Finset.range (k - 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h0mem]
      refine Nat.add_le_add (Nat.mul_le_mul_right _ (hW_card_zero k hk2)) ?_
      split_ifs with hk3
      · have herase : (Finset.range (k - 1)).erase 0 = Finset.Icc 1 (k - 2) := by
          ext a; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
        rw [herase]
        refine Finset.sum_le_sum (fun a ha => ?_)
        have ha' := Finset.mem_Icc.mp ha
        exact Nat.mul_le_mul_right _ (hW_card_pos k a hk3 ha'.1 (by omega))
      · have herase : (Finset.range (k - 1)).erase 0 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro a ha
          simp only [Finset.mem_erase, Finset.mem_range] at ha; omega
        rw [herase, Finset.sum_empty]
    refine le_trans (Finset.sum_le_sum hsplit_a) ?_
    rw [Finset.sum_add_distrib]
    refine Nat.add_le_add_left ?_ _
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc 2 N).filter (fun k => 3 ≤ k) = Finset.Icc 3 N := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt]
  have hE_real : (E.card : ℝ) ≤
      (∑ k ∈ Finset.Icc 2 N, ((N - d : ℕ) : ℝ) ^ (k - 2) * (N : ℝ) ^ (N - k)) +
      (∑ k ∈ Finset.Icc 3 N, ((k - 2 : ℕ) : ℝ) * ((N : ℝ) * ((N - d : ℕ) : ℝ) ^ (k - 3) * (N : ℝ) ^ (N - k))) := by
    have hnat2 : ∑ k ∈ Finset.Icc 3 N, ∑ _a ∈ Finset.Icc 1 (k - 2), N * (N - d) ^ (k - 3) * N ^ (N - k) =
        ∑ k ∈ Finset.Icc 3 N, (k - 2) * (N * (N - d) ^ (k - 3) * N ^ (N - k)) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
    rw [hnat2] at hE_split
    exact_mod_cast hE_split
  rw [card_Fcol_eq huv, Nat.cast_pow]
  refine le_trans (div_le_div_of_nonneg_right hE_real (by positivity)) ?_
  rw [add_div]
  have hr_eq : 1 - (d : ℝ) / (N : ℝ) = ((N - d : ℕ) : ℝ) / (N : ℝ) := by
    rw [Nat.cast_sub hdN]; field_simp [hNpos.ne']
  have hr0 : 0 ≤ 1 - (d : ℝ) / (N : ℝ) := by
    rw [hr_eq]; positivity
  -- Bound Term 1 by `1 / (d * N)`.
  have hT1 : (∑ k ∈ Finset.Icc 2 N, ((N - d : ℕ) : ℝ) ^ (k - 2) * (N : ℝ) ^ (N - k)) /
      ((N : ℝ) ^ (N - 1) * (N : ℝ)) ≤ 1 / ((d : ℝ) * (N : ℝ)) := by
    rw [Finset.sum_div]
    have hrew : ∀ k ∈ Finset.Icc 2 N,
        ((N - d : ℕ) : ℝ) ^ (k - 2) * (N : ℝ) ^ (N - k) / ((N : ℝ) ^ (N - 1) * (N : ℝ)) =
          (1 / (N : ℝ) ^ 2) * (1 - (d : ℝ) / (N : ℝ)) ^ (k - 2) := by
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      rw [hr_eq, div_pow]
      have hpow : (N : ℝ) ^ (N - 1) * (N : ℝ) = (N : ℝ) ^ 2 * (N : ℝ) ^ (k - 2) * (N : ℝ) ^ (N - k) := by
        rw [← pow_succ, ← pow_add, ← pow_add]; congr 1; omega
      rw [hpow]
      field_simp [hNpos.ne']
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
    have hbij : ∑ k ∈ Finset.Icc 2 N, (1 - (d : ℝ) / (N : ℝ)) ^ (k - 2) =
        ∑ m ∈ Finset.range (N - 1), (1 - (d : ℝ) / (N : ℝ)) ^ m := by
      refine Finset.sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
      · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
      · intro m hm; simp only [Finset.mem_range] at hm
        exact ⟨m + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hbij]
    calc (1 / (N : ℝ) ^ 2) * ∑ m ∈ Finset.range (N - 1), (1 - (d : ℝ) / (N : ℝ)) ^ m
        ≤ (1 / (N : ℝ) ^ 2) * ((N : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left (geom_sum_one_sub_le hd1 hdN (N - 1)) (by positivity)
      _ = 1 / ((d : ℝ) * (N : ℝ)) := by field_simp [hNpos.ne', hdpos.ne']
  -- Bound Term 2 by `1 / d^2`.
  have hT2 : (∑ k ∈ Finset.Icc 3 N, ((k - 2 : ℕ) : ℝ) *
        ((N : ℝ) * ((N - d : ℕ) : ℝ) ^ (k - 3) * (N : ℝ) ^ (N - k))) /
      ((N : ℝ) ^ (N - 1) * (N : ℝ)) ≤ 1 / (d : ℝ) ^ 2 := by
    rw [Finset.sum_div]
    have hrew : ∀ k ∈ Finset.Icc 3 N,
        ((k - 2 : ℕ) : ℝ) * ((N : ℝ) * ((N - d : ℕ) : ℝ) ^ (k - 3) * (N : ℝ) ^ (N - k)) /
          ((N : ℝ) ^ (N - 1) * (N : ℝ)) =
          (1 / (N : ℝ) ^ 2) * (((k - 2 : ℕ) : ℝ) * (1 - (d : ℝ) / (N : ℝ)) ^ (k - 3)) := by
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      rw [hr_eq, div_pow]
      have hpow : (N : ℝ) ^ (N - 1) * (N : ℝ) =
          (N : ℝ) ^ 2 * (N : ℝ) ^ (k - 3) * (N : ℝ) ^ (N - k) * (N : ℝ) := by
        rw [← pow_succ, ← pow_add, ← pow_add, ← pow_succ]; congr 1; omega
      rw [hpow]
      field_simp [hNpos.ne']
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
    -- Compare `∑_{k=3}^N (k - 2) r^{k - 3}` with `(∑_{i < N} r^i)^2`.
    have hsq_ge : ∑ k ∈ Finset.Icc 3 N, ((k - 2 : ℕ) : ℝ) * (1 - (d : ℝ) / (N : ℝ)) ^ (k - 3) ≤
        (∑ i ∈ Finset.range N, (1 - (d : ℝ) / (N : ℝ)) ^ i) ^ 2 := by
      set r : ℝ := 1 - (d : ℝ) / (N : ℝ)
      have h1 : ∑ k ∈ Finset.Icc 3 N, ((k - 2 : ℕ) : ℝ) * r ^ (k - 3) =
          ∑ k ∈ Finset.Icc 3 N, ∑ j ∈ Finset.range (k - 2), r ^ j * r ^ (k - 3 - j) := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
        have hconst : ∀ j ∈ Finset.range (k - 2), r ^ j * r ^ (k - 3 - j) = r ^ (k - 3) := by
          intro j hj
          have hj' := Finset.mem_range.mp hj
          rw [← pow_add]; congr 1; omega
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [h1, sq, Finset.sum_mul_sum, ← Finset.sum_product']
      let P : Finset (ℕ × ℕ) :=
        (Finset.Icc 3 N).biUnion (fun k => (Finset.range (k - 2)).image (fun j => (j, k - 3 - j)))
      have hPsub : P ⊆ Finset.range N ×ˢ Finset.range N := by
        intro ⟨a, b⟩ hab
        obtain ⟨k, hk, hj⟩ := Finset.mem_biUnion.mp hab
        obtain ⟨j, hjr, heq⟩ := Finset.mem_image.mp hj
        have hk' := Finset.mem_Icc.mp hk
        have hj' := Finset.mem_range.mp hjr
        have ha : j = a := (Prod.mk.inj heq).1
        have hb : k - 3 - j = b := (Prod.mk.inj heq).2
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      have hPdisj : Set.PairwiseDisjoint (Finset.Icc 3 N : Set ℕ)
          (fun k => (Finset.range (k - 2)).image (fun j => (j, k - 3 - j))) := by
        intro k₁ hk₁ k₂ hk₂ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨a, b⟩ h1 h2
        obtain ⟨j₁, hj₁, heq₁⟩ := Finset.mem_image.mp h1
        obtain ⟨j₂, hj₂, heq₂⟩ := Finset.mem_image.mp h2
        have hk₁' := Finset.mem_Icc.mp hk₁
        have hk₂' := Finset.mem_Icc.mp hk₂
        have hj₁' := Finset.mem_range.mp hj₁
        have hj₂' := Finset.mem_range.mp hj₂
        have ha₁ : j₁ = a := (Prod.mk.inj heq₁).1
        have hb₁ : k₁ - 3 - j₁ = b := (Prod.mk.inj heq₁).2
        have ha₂ : j₂ = a := (Prod.mk.inj heq₂).1
        have hb₂ : k₂ - 3 - j₂ = b := (Prod.mk.inj heq₂).2
        exact hne (by omega)
      have hPsum : ∑ k ∈ Finset.Icc 3 N, ∑ j ∈ Finset.range (k - 2), r ^ j * r ^ (k - 3 - j) =
          ∑ p ∈ P, r ^ p.1 * r ^ p.2 := by
        rw [Finset.sum_biUnion hPdisj]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        rw [Finset.sum_image]
        intro a _ b _ hab; exact (Prod.mk.inj hab).1
      rw [hPsum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun p _ _ => by positivity)
    calc (1 / (N : ℝ) ^ 2) * ∑ k ∈ Finset.Icc 3 N, ((k - 2 : ℕ) : ℝ) * (1 - (d : ℝ) / (N : ℝ)) ^ (k - 3)
        ≤ (1 / (N : ℝ) ^ 2) * (∑ i ∈ Finset.range N, (1 - (d : ℝ) / (N : ℝ)) ^ i) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_ge (by positivity)
      _ ≤ (1 / (N : ℝ) ^ 2) * ((N : ℝ) / (d : ℝ)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => pow_nonneg hr0 _))
            (geom_sum_one_sub_le hd1 hdN N) 2
      _ = 1 / (d : ℝ) ^ 2 := by field_simp [hNpos.ne', hdpos.ne']
  linarith

/-- Conditional expected trail length on `Fcol` (used in Theorem 5(iii) and M4 Theorem 9(i)). -/
theorem condExpect_trailLen_Fcol_le {N d L : ℕ}
    (hd_lo : 8 * N ≤ d ^ 2) (hd_hi : 4 * d ≤ N) (hL : 1 ≤ L)
    (u v : Fin N) (huv : u ≠ v) (_hu : d ≤ u.val) (_hv : d ≤ v.val) :
    let Fcol := Finset.univ.filter (fun f : Fin N → Fin N => f u = f v)
    (∑ f ∈ Fcol, ∑ x : Fin N, (trailLen d f L x : ℝ)) / ((Fcol.card : ℝ) * (N : ℝ)) ≤
      ((N : ℝ) / (d : ℝ)) * (1 + 2 * (L : ℝ) / (d : ℝ)) := by
  intro Fcol
  have hN2 : 2 ≤ N := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩ |>.trans_eq (Fintype.card_fin N)
  have hd1 : 1 ≤ d := by nlinarith
  have hd32 : 32 ≤ d := by nlinarith
  have hN128 : 128 ≤ N := by omega
  have hdN : d ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  -- Layer-cake representation: `trailLen d f L x = ∑ t ∈ range L, if t < trailLen then 1 else 0`.
  have hlayer : ∀ f : Fin N → Fin N, ∀ x : Fin N,
      (trailLen d f L x : ℝ) = ∑ t ∈ Finset.range L, if t < trailLen d f L x then (1 : ℝ) else 0 := by
    intro f x
    rw [Finset.sum_boole]
    have hfilt : (Finset.range L).filter (fun t => t < trailLen d f L x) =
        Finset.range (trailLen d f L x) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range]
      have hle := trailLen_le (d := d) (L := L) f x
      omega
    rw [hfilt, Finset.card_range]
  have hsum_eq : (∑ f ∈ Fcol, ∑ x : Fin N, (trailLen d f L x : ℝ)) / ((Fcol.card : ℝ) * (N : ℝ)) =
      ∑ t ∈ Finset.range L,
        ((Finset.univ.filter (fun p : (Fin N → Fin N) × Fin N =>
          p.1 u = p.1 v ∧ ∀ k : ℕ, 1 ≤ k → k ≤ t → d ≤ (p.1^[k] p.2).val)).card : ℝ) /
          ((Fcol.card : ℝ) * (N : ℝ)) := by
    have hrew : ∑ f ∈ Fcol, ∑ x : Fin N, (trailLen d f L x : ℝ) =
        ∑ t ∈ Finset.range L,
          ((Finset.univ.filter (fun p : (Fin N → Fin N) × Fin N =>
            p.1 u = p.1 v ∧ ∀ k : ℕ, 1 ≤ k → k ≤ t → d ≤ (p.1^[k] p.2).val)).card : ℝ) := by
      simp_rw [hlayer]
      rw [Finset.sum_comm]
      calc ∑ x : Fin N, ∑ f ∈ Fcol, ∑ t ∈ Finset.range L,
              (if t < trailLen d f L x then (1 : ℝ) else 0)
          = ∑ x : Fin N, ∑ t ∈ Finset.range L, ∑ f ∈ Fcol,
              (if t < trailLen d f L x then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
        _ = ∑ t ∈ Finset.range L, ∑ x : Fin N, ∑ f ∈ Fcol,
              (if t < trailLen d f L x then (1 : ℝ) else 0) := Finset.sum_comm
        _ = ∑ t ∈ Finset.range L,
              ((Finset.univ.filter (fun p : (Fin N → Fin N) × Fin N =>
                p.1 u = p.1 v ∧ ∀ k : ℕ, 1 ≤ k → k ≤ t → d ≤ (p.1^[k] p.2).val)).card : ℝ) := by
            refine Finset.sum_congr rfl (fun t ht => ?_)
            have htL : t < L := Finset.mem_range.mp ht
            rw [Finset.card_filter, Nat.cast_sum]
            have hprod : (Finset.univ : Finset ((Fin N → Fin N) × Fin N)) =
                Finset.univ ×ˢ Finset.univ := Finset.univ_product_univ.symm
            rw [hprod, Finset.sum_product_right]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl (fun f _ => ?_)
            have hlt : t < trailLen d f L x ↔ ∀ k : ℕ, 1 ≤ k → k ≤ t → d ≤ (f^[k] x).val :=
              lt_trailLen_iff hL htL
            by_cases h1 : f u = f v <;> by_cases h2 : ∀ k : ℕ, 1 ≤ k → k ≤ t → d ≤ (f^[k] x).val
            · simp [h1, hlt.mpr h2]; exact h2
            · have hnot : ¬ (t < trailLen d f L x) := fun h => h2 (hlt.mp h)
              simp [h1, h2, hnot]
            · simp [h1]
            · simp [h1]
    rw [hrew, Finset.sum_div]
  rw [hsum_eq]
  -- Bound each `t`-term by `(1 - d/N)^t + 2 N / d^2`.
  have hterm : ∀ t ∈ Finset.range L,
      ((Finset.univ.filter (fun p : (Fin N → Fin N) × Fin N =>
        p.1 u = p.1 v ∧ ∀ k : ℕ, 1 ≤ k → k ≤ t → d ≤ (p.1^[k] p.2).val)).card : ℝ) /
        ((Fcol.card : ℝ) * (N : ℝ)) ≤
        (1 - (d : ℝ) / (N : ℝ)) ^ t + 2 * (N : ℝ) / (d : ℝ) ^ 2 := by
    intro t _
    let E_t := Finset.univ.filter (fun p : (Fin N → Fin N) × Fin N =>
      p.1 u = p.1 v ∧ ∀ k : ℕ, 1 ≤ k → k ≤ t → d ≤ (p.1^[k] p.2).val)
    let C1 := Finset.univ.filter (fun p : (Fin N → Fin N) × Fin N =>
      p.1 u = p.1 v ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ t → d ≤ (p.1^[k] p.2).val) ∧
      Function.Injective (fun i : Fin (t + 1) => p.1^[i.val] p.2))
    let C2a := Finset.univ.filter (fun p : (Fin N → Fin N) × Fin N =>
      p.1 u = p.1 v ∧
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ N - 1 ∧
        Function.Injective (fun i : Fin k => p.1^[i.val] p.2) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ k → d ≤ (p.1^[j] p.2).val) ∧
        (∃ r : Fin k, p.1^[k] p.2 = p.1^[r.val] p.2) ∧
        ¬ (u ∈ Finset.univ.image (fun i : Fin k => p.1^[i.val] p.2) ∧
           v ∈ Finset.univ.image (fun i : Fin k => p.1^[i.val] p.2)))
    let C2b1 := Finset.univ.filter (fun p : (Fin N → Fin N) × Fin N =>
      p.1 u = p.1 v ∧
      ∃ k : ℕ, 2 ≤ k ∧ k ≤ N ∧
        ∃ a : ℕ, a + 1 < k ∧
          Function.Injective (fun i : Fin k => p.1^[i.val] p.2) ∧
          (∀ j : ℕ, 1 ≤ j → j < k → d ≤ (p.1^[j] p.2).val) ∧
          p.1^[a] p.2 = u ∧ p.1^[k - 1] p.2 = v)
    let C2b2 := Finset.univ.filter (fun p : (Fin N → Fin N) × Fin N =>
      p.1 u = p.1 v ∧
      ∃ k : ℕ, 2 ≤ k ∧ k ≤ N ∧
        ∃ a : ℕ, a + 1 < k ∧
          Function.Injective (fun i : Fin k => p.1^[i.val] p.2) ∧
          (∀ j : ℕ, 1 ≤ j → j < k → d ≤ (p.1^[j] p.2).val) ∧
          p.1^[a] p.2 = v ∧ p.1^[k - 1] p.2 = u)
    have hcov : E_t ⊆ C1 ∪ (C2a ∪ (C2b1 ∪ C2b2)) := by
      intro ⟨f, x⟩ hp
      obtain ⟨hfuv, hnonDP⟩ := (Finset.mem_filter.mp hp).2
      dsimp only at hfuv hnonDP
      by_cases hinj : Function.Injective (fun i : Fin (t + 1) => f^[i.val] x)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfuv, hnonDP, hinj⟩)
      · refine Finset.mem_union_right _ ?_
        have hex : ∃ k : ℕ, 1 ≤ k ∧ k ≤ t ∧ ∃ j : ℕ, j < k ∧ f^[j] x = f^[k] x := by
          unfold Function.Injective at hinj
          push Not at hinj
          obtain ⟨i, j, hfeq, hne⟩ := hinj
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · exact ⟨j.val, by omega, by omega, i.val, hlt, hfeq⟩
          · exact ⟨i.val, by omega, by omega, j.val, hgt, hfeq.symm⟩
        let k := Nat.find hex
        obtain ⟨hk1, hkt, r, hrk, hreq⟩ := Nat.find_spec hex
        have hinj_k : Function.Injective (fun i : Fin k => f^[i.val] x) := by
          intro a b hab
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · exact Nat.find_min hex b.isLt ⟨by omega, by omega, a.val, hlt, hab⟩
          · exact Nat.find_min hex a.isLt ⟨by omega, by omega, b.val, hgt, hab.symm⟩
        have hkN : k ≤ N := by
          have := Fintype.card_le_of_injective _ hinj_k
          rwa [Fintype.card_fin, Fintype.card_fin] at this
        let S_k := Finset.univ.image (fun i : Fin k => f^[i.val] x)
        by_cases hboth : u ∈ S_k ∧ v ∈ S_k
        · refine Finset.mem_union_right _ ?_
          obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hboth.1
          obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hboth.2
          have hab_ne : a.val ≠ b.val := by
            intro h; apply huv; rw [← ha, ← hb, h]
          have hk2 : 2 ≤ k := by omega
          have hmax : a.val = k - 1 ∨ b.val = k - 1 := by
            by_contra hneither
            push Not at hneither
            have hnext : f^[a.val + 1] x = f^[b.val + 1] x := by
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ha, hb, hfuv]
            have heq := @hinj_k ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩ hnext
            have hval := congrArg Fin.val heq
            dsimp at hval; omega
          rcases hmax with ha_top | hb_top
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfuv, k, hk2, hkN, b.val, by omega,
              hinj_k, fun j hj1 hjk => hnonDP j hj1 (by omega), hb, by rw [← ha_top]; exact ha⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfuv, k, hk2, hkN, a.val, by omega,
              hinj_k, fun j hj1 hjk => hnonDP j hj1 (by omega), ha, by rw [← hb_top]; exact hb⟩)
        · refine Finset.mem_union_left _ ?_
          have hkN1 : k ≤ N - 1 := by
            have hScard : S_k.card = k := by
              rw [Finset.card_image_of_injective _ hinj_k, Finset.card_univ, Fintype.card_fin]
            have hnotall : S_k ≠ Finset.univ := by
              intro hall
              apply hboth
              rw [hall]; exact ⟨Finset.mem_univ u, Finset.mem_univ v⟩
            have hlt : S_k.card < (Finset.univ : Finset (Fin N)).card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hnotall⟩)
            rw [hScard, Finset.card_univ, Fintype.card_fin] at hlt
            omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfuv, k, hk1, hkN1, hinj_k,
            fun j hj1 hjk => hnonDP j hj1 (by omega), ⟨⟨r, hrk⟩, hreq.symm⟩, hboth⟩
    have hcard_union : (E_t.card : ℝ) ≤ (C1.card : ℝ) + (C2a.card : ℝ) + (C2b1.card : ℝ) + (C2b2.card : ℝ) := by
      have h1 : E_t.card ≤ C1.card + C2a.card + C2b1.card + C2b2.card := by
        calc E_t.card ≤ (C1 ∪ (C2a ∪ (C2b1 ∪ C2b2))).card := Finset.card_le_card hcov
          _ ≤ C1.card + (C2a ∪ (C2b1 ∪ C2b2)).card := Finset.card_union_le _ _
          _ ≤ C1.card + (C2a.card + (C2b1 ∪ C2b2).card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ ≤ C1.card + (C2a.card + (C2b1.card + C2b2.card)) :=
              Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _
          _ = C1.card + C2a.card + C2b1.card + C2b2.card := by omega
      exact_mod_cast h1
    have hden_nonneg : (0 : ℝ) ≤ (Fcol.card : ℝ) * (N : ℝ) := by positivity
    have hdiv := div_le_div_of_nonneg_right hcard_union hden_nonneg
    simp only [add_div] at hdiv
    have h1 : (C1.card : ℝ) / ((Fcol.card : ℝ) * (N : ℝ)) ≤ (1 - (d : ℝ) / (N : ℝ)) ^ t :=
      prob_Fcol_distinct_nonDP_le (t := t) hdN huv
    have h2 : (C2a.card : ℝ) / ((Fcol.card : ℝ) * (N : ℝ)) ≤ (N : ℝ) / (d : ℝ) ^ 2 :=
      prob_Fcol_repeat_notBoth_le hd1 hdN huv
    have h3 : (C2b1.card : ℝ) / ((Fcol.card : ℝ) * (N : ℝ)) ≤ 1 / ((d : ℝ) * (N : ℝ)) + 1 / (d : ℝ) ^ 2 :=
      prob_Fcol_ordered_uv_loop_le hd1 hdN huv (Or.inl ⟨rfl, rfl⟩)
    have h4 : (C2b2.card : ℝ) / ((Fcol.card : ℝ) * (N : ℝ)) ≤ 1 / ((d : ℝ) * (N : ℝ)) + 1 / (d : ℝ) ^ 2 :=
      prob_Fcol_ordered_uv_loop_le hd1 hdN huv (Or.inr ⟨rfl, rfl⟩)
    have hloop_le : 2 * (1 / ((d : ℝ) * (N : ℝ)) + 1 / (d : ℝ) ^ 2) ≤ (N : ℝ) / (d : ℝ) ^ 2 := by
      have h1_le : 1 / ((d : ℝ) * (N : ℝ)) ≤ 1 / (d : ℝ) ^ 2 := by
        rw [one_div_le_one_div (by positivity) (by positivity)]
        have : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdN
        nlinarith
      have h4N : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 4 ≤ N by omega)
      have h4_le : 4 / (d : ℝ) ^ 2 ≤ (N : ℝ) / (d : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right h4N (by positivity)
      have hrew : 2 * (1 / (d : ℝ) ^ 2 + 1 / (d : ℝ) ^ 2) = 4 / (d : ℝ) ^ 2 := by ring
      linarith
    have hsum_bd : (C1.card : ℝ) / ((Fcol.card : ℝ) * (N : ℝ)) +
        (C2a.card : ℝ) / ((Fcol.card : ℝ) * (N : ℝ)) +
        (C2b1.card : ℝ) / ((Fcol.card : ℝ) * (N : ℝ)) +
        (C2b2.card : ℝ) / ((Fcol.card : ℝ) * (N : ℝ)) ≤
        (1 - (d : ℝ) / (N : ℝ)) ^ t + 2 * (N : ℝ) / (d : ℝ) ^ 2 := by
      have h2N : (N : ℝ) / (d : ℝ) ^ 2 + (N : ℝ) / (d : ℝ) ^ 2 = 2 * (N : ℝ) / (d : ℝ) ^ 2 := by ring
      linarith
    exact le_trans hdiv hsum_bd
  calc ∑ t ∈ Finset.range L,
          ((Finset.univ.filter (fun p : (Fin N → Fin N) × Fin N =>
            p.1 u = p.1 v ∧ ∀ k : ℕ, 1 ≤ k → k ≤ t → d ≤ (p.1^[k] p.2).val)).card : ℝ) /
            ((Fcol.card : ℝ) * (N : ℝ))
      ≤ ∑ t ∈ Finset.range L, ((1 - (d : ℝ) / (N : ℝ)) ^ t + 2 * (N : ℝ) / (d : ℝ) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (∑ t ∈ Finset.range L, (1 - (d : ℝ) / (N : ℝ)) ^ t) +
          (L : ℝ) * (2 * (N : ℝ) / (d : ℝ) ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (N : ℝ) / (d : ℝ) + (L : ℝ) * (2 * (N : ℝ) / (d : ℝ) ^ 2) := by
        linarith [geom_sum_one_sub_le hd1 hdN L]
    _ = ((N : ℝ) / (d : ℝ)) * (1 + 2 * (L : ℝ) / (d : ℝ)) := by
        field_simp [hdpos.ne']

/-- **Theorem 5 (conjunct 3).** Conditional expected work of SFP on `Fcol`. -/
theorem sfp_cond_expWork_le {N d L w K₂ : ℕ}
    (hd_lo : 8 * N ≤ d ^ 2) (hd_hi : 4 * d ≤ N) (hL : 1 ≤ L)
    (u v : Fin N) (huv : u ≠ v) (hu : d ≤ u.val) (hv : d ≤ v.val) :
    let Fcol := Finset.univ.filter (fun f : Fin N → Fin N => f u = f v)
    (∑ p ∈ Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin w → Fin N) × (Fin K₂ → Fin N) => p.1 u = p.1 v),
      sfpCollectWork (d := d) (L := L) p.1 p.2.1 p.2.2) / ((Fcol.card : ℝ) * (N : ℝ) ^ (w + K₂)) ≤
      ((w : ℝ) + (K₂ : ℝ)) * ((N : ℝ) / (d : ℝ)) * (1 + 2 * (L : ℝ) / (d : ℝ)) := by
  intro Fcol
  have hN2 : 2 ≤ N := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩ |>.trans_eq (Fintype.card_fin N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  -- Coordinate marginalization: average of `trailLen d f L (x₁ i)` over `x₁, x₂` equals average over `x : Fin N`.
  have havg_coord : ∀ {m : ℕ} (i : Fin m) (g : Fin N → ℝ),
      ∑ x : Fin m → Fin N, g (x i) = (N : ℝ) ^ (m - 1) * ∑ z : Fin N, g z := by
    intro m i g
    have hm : 1 ≤ m := Nat.pos_of_ne_zero (Fin.pos i |>.ne')
    let e : (Fin m → Fin N) ≃ Fin N × ({j : Fin m // j ≠ i} → Fin N) :=
      { toFun := fun x => (x i, fun j => x j.1)
        invFun := fun p j => if hj : j = i then p.1 else p.2 ⟨j, hj⟩
        left_inv := fun x => by funext j; by_cases hj : j = i <;> simp [hj]
        right_inv := fun ⟨z, y⟩ => by
          apply Prod.ext
          · simp
          · funext ⟨j, hj⟩; simp [hj] }
    rw [Fintype.sum_equiv e (fun x => g (x i)) (fun p => g p.1) (fun _ => rfl), Fintype.sum_prod_type]
    have hinner : ∀ z : Fin N, ∑ _y : ({j : Fin m // j ≠ i} → Fin N), g z =
        ((Fintype.card ({j : Fin m // j ≠ i} → Fin N) : ℕ) : ℝ) * g z := by
      intro z; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_fin, Nat.cast_pow]
  have hfilt_prod : Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin w → Fin N) × (Fin K₂ → Fin N) =>
      p.1 u = p.1 v) = Fcol ×ˢ (Finset.univ ×ˢ Finset.univ) := by
    ext ⟨f, x₁, x₂⟩
    simp [Fcol]
  rw [hfilt_prod, Finset.sum_product]
  have hinner_f : ∀ f : Fin N → Fin N,
      ∑ p ∈ (Finset.univ : Finset (Fin w → Fin N)) ×ˢ (Finset.univ : Finset (Fin K₂ → Fin N)),
        sfpCollectWork (d := d) (L := L) f p.1 p.2 =
        ((w : ℝ) + (K₂ : ℝ)) * (N : ℝ) ^ (w + K₂ - 1) * ∑ z : Fin N, (trailLen d f L z : ℝ) := by
    intro f
    rw [Finset.sum_product]
    unfold sfpCollectWork
    simp_rw [Finset.sum_add_distrib]
    have h1 : ∑ x₁ : Fin w → Fin N, ∑ _x₂ : Fin K₂ → Fin N, ∑ i : Fin w, (trailLen d f L (x₁ i) : ℝ) =
        (w : ℝ) * (N : ℝ) ^ (w + K₂ - 1) * ∑ z : Fin N, (trailLen d f L z : ℝ) := by
      have hc : ∀ x₁ : Fin w → Fin N,
          ∑ _x₂ : Fin K₂ → Fin N, ∑ i : Fin w, (trailLen d f L (x₁ i) : ℝ) =
            (N : ℝ) ^ K₂ * ∑ i : Fin w, (trailLen d f L (x₁ i) : ℝ) := by
        intro x₁
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      simp_rw [hc, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      by_cases hw0 : w = 0
      · subst hw0; simp
      · have hw1 : 1 ≤ w := Nat.pos_of_ne_zero hw0
        have hterm : ∀ i : Fin w, ∑ x₁ : Fin w → Fin N, (trailLen d f L (x₁ i) : ℝ) =
            (N : ℝ) ^ (w - 1) * ∑ z : Fin N, (trailLen d f L z : ℝ) :=
          fun i => havg_coord i (fun z => (trailLen d f L z : ℝ))
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hpow : (N : ℝ) ^ K₂ * (N : ℝ) ^ (w - 1) = (N : ℝ) ^ (w + K₂ - 1) := by
          rw [← pow_add]; congr 1; omega
        calc (N : ℝ) ^ K₂ * ((w : ℝ) * ((N : ℝ) ^ (w - 1) * ∑ z : Fin N, (trailLen d f L z : ℝ)))
            = (w : ℝ) * ((N : ℝ) ^ K₂ * (N : ℝ) ^ (w - 1)) * ∑ z : Fin N, (trailLen d f L z : ℝ) := by ring
          _ = (w : ℝ) * (N : ℝ) ^ (w + K₂ - 1) * ∑ z : Fin N, (trailLen d f L z : ℝ) := by rw [hpow]
    have h2 : ∑ _x₁ : Fin w → Fin N, ∑ x₂ : Fin K₂ → Fin N, ∑ j : Fin K₂, (trailLen d f L (x₂ j) : ℝ) =
        (K₂ : ℝ) * (N : ℝ) ^ (w + K₂ - 1) * ∑ z : Fin N, (trailLen d f L z : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Finset.sum_comm]
      by_cases hK0 : K₂ = 0
      · subst hK0; simp
      · have hK1 : 1 ≤ K₂ := Nat.pos_of_ne_zero hK0
        have hterm : ∀ j : Fin K₂, ∑ x₂ : Fin K₂ → Fin N, (trailLen d f L (x₂ j) : ℝ) =
            (N : ℝ) ^ (K₂ - 1) * ∑ z : Fin N, (trailLen d f L z : ℝ) :=
          fun j => havg_coord j (fun z => (trailLen d f L z : ℝ))
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hpow : (N : ℝ) ^ w * (N : ℝ) ^ (K₂ - 1) = (N : ℝ) ^ (w + K₂ - 1) := by
          rw [← pow_add]; congr 1; omega
        calc (N : ℝ) ^ w * ((K₂ : ℝ) * ((N : ℝ) ^ (K₂ - 1) * ∑ z : Fin N, (trailLen d f L z : ℝ)))
            = (K₂ : ℝ) * ((N : ℝ) ^ w * (N : ℝ) ^ (K₂ - 1)) * ∑ z : Fin N, (trailLen d f L z : ℝ) := by ring
          _ = (K₂ : ℝ) * (N : ℝ) ^ (w + K₂ - 1) * ∑ z : Fin N, (trailLen d f L z : ℝ) := by rw [hpow]
    rw [h1, h2]; ring
  simp_rw [hinner_f, ← Finset.mul_sum]
  by_cases hwK : w + K₂ = 0
  · have hw0 : w = 0 := by omega
    have hK0 : K₂ = 0 := by omega
    subst hw0; subst hK0
    simp
  · have hpow : (N : ℝ) ^ (w + K₂) = (N : ℝ) ^ (w + K₂ - 1) * (N : ℝ) := by
      rw [← pow_succ]; congr 1; omega
    have hrew : ((w : ℝ) + (K₂ : ℝ)) * (N : ℝ) ^ (w + K₂ - 1) *
          (∑ f ∈ Fcol, ∑ z : Fin N, (trailLen d f L z : ℝ)) /
          ((Fcol.card : ℝ) * (N : ℝ) ^ (w + K₂)) =
        ((w : ℝ) + (K₂ : ℝ)) *
          ((∑ f ∈ Fcol, ∑ z : Fin N, (trailLen d f L z : ℝ)) / ((Fcol.card : ℝ) * (N : ℝ))) := by
      rw [hpow]
      have hFpos : (0 : ℝ) < (Fcol.card : ℝ) := by
        rw [card_Fcol_eq huv]; positivity
      field_simp [hNpos.ne', hFpos.ne']
    rw [hrew, mul_assoc]
    exact mul_le_mul_of_nonneg_left (condExpect_trailLen_Fcol_le hd_lo hd_hi hL u v huv hu hv)
      (by positivity)

/-! ### Part 2: Step-1 ancestors and Theorem 5 (conjunct 2) upper bound on `pGold` -/

def dpSet (N d : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun x : Fin N => x.val < d)

def step1Anc {N : ℕ} (d : ℕ) (f : Fin N → Fin N) (u v : Fin N) : Finset (Fin N) :=
  branchAnc d f u v ∪ (dpSet N d).filter (fun x => f x ∈ branchAnc d f u v)

lemma card_dpSet {N d : ℕ} (hdN : d ≤ N) : (dpSet N d).card = d := by
  let e : ↥(dpSet N d) ≃ Fin d :=
    { toFun := fun ⟨x, hx⟩ => ⟨x.val, (Finset.mem_filter.mp hx).2⟩
      invFun := fun i => ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
      left_inv := fun ⟨x, _⟩ => by apply Subtype.ext; ext; rfl
      right_inv := fun i => by ext; rfl }
  have hc := Fintype.card_congr e
  simpa only [Fintype.card_coe, Fintype.card_fin] using hc

private lemma mem_step1Anc_of_trail_hit {N d L : ℕ} {f : Fin N → Fin N} {x u v : Fin N}
    (hhit : trailHitsDP d L f x) (_huv : u ≠ v) (hfuv : f u = f v) (hu : d ≤ u.val)
    {t : ℕ} (ht : t < trailLen d f L x) (hfx : f^[t] x = u) :
    x ∈ step1Anc d f u v := by
  have havoid : ∀ i < t, f^[i] x ≠ u ∧ f^[i] x ≠ v := by
    intro i hi
    refine ⟨?_, ?_⟩
    · intro hiu
      have := trailHitsDP_prefix_inj hhit (lt_trans hi ht) ht (hiu.trans hfx.symm)
      omega
    · intro hiv
      have hnext : f^[i + 1] x = f^[t + 1] x := by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hiv, hfx, hfuv]
      by_cases ht1 : t + 1 < trailLen d f L x
      · have := trailHitsDP_prefix_inj hhit (by omega) ht1 hnext
        omega
      · have hteq : t + 1 = trailLen d f L x := by omega
        have hdp : (f^[i + 1] x).val < d := by rw [hnext, hteq]; exact hhit.2
        have hndp : d ≤ (f^[i + 1] x).val := trailLen_mem_nonDP (L := L) (by omega) (by omega)
        omega
  by_cases hxd : d ≤ x.val
  · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, t, ?_, hfx⟩)
    intro i hi
    refine ⟨?_, (havoid i hi).1, (havoid i hi).2⟩
    cases i with
    | zero => exact hxd
    | succ i' => exact trailLen_mem_nonDP (L := L) (Nat.succ_pos i') (lt_trans hi ht)
  · have hxlt : x.val < d := Nat.lt_of_not_ge hxd
    have ht1 : 1 ≤ t := by
      cases t with
      | zero => rw [Function.iterate_zero_apply] at hfx; rw [hfx] at hxlt; omega
      | succ _ => exact Nat.succ_pos _
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxlt⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ (f x), t - 1, ?_, ?_⟩⟩)
    · intro j hj
      have hiter : f^[j] (f x) = f^[j + 1] x := (Function.iterate_succ_apply f j x).symm
      rw [hiter]
      exact ⟨trailLen_mem_nonDP (L := L) (by omega) (by omega),
        (havoid (j + 1) (by omega)).1, (havoid (j + 1) (by omega)).2⟩
    · have hiter : f^[t - 1] (f x) = f^[t] x := by
        rw [← Function.iterate_succ_apply]; congr 1; omega
      rw [hiter, hfx]

lemma trailsCollideAt_mem_step1Anc {N d L : ℕ} {f : Fin N → Fin N} {x y u v : Fin N}
    (hcol : trailsCollideAt d L f x y u v) (hu : d ≤ u.val) (hv : d ≤ v.val) :
    x ∈ step1Anc d f u v ∧ y ∈ step1Anc d f v u := by
  obtain ⟨hx, hy, _, huv, hfuv, ⟨t₁, ht₁, hfx⟩, ⟨t₂, ht₂, hfy⟩⟩ := hcol
  exact ⟨mem_step1Anc_of_trail_hit hx huv hfuv hu ht₁ hfx,
    mem_step1Anc_of_trail_hit hy huv.symm hfuv.symm hv ht₂ hfy⟩

/-- Expectation of `|ancOnRestr A g u| * |ancOnRestr A g v|` over uniform `g : ↥A → Fin N`
is bounded by `(N / d)^2`. -/
lemma expect_branchAnc_prod_le {N d : ℕ} (hd1 : 1 ≤ d) (hdN : d + 2 ≤ N)
    {u v : Fin N} (huv : u ≠ v) (hu : d ≤ u.val) (hv : d ≤ v.val) :
    let A : Finset (Fin N) := ((nonDPSet N d).erase u).erase v
    (∑ g : ↥A → Fin N, ((ancOnRestr A g u).card : ℝ) * ((ancOnRestr A g v).card : ℝ)) /
      ((N : ℝ) ^ A.card) ≤ ((N : ℝ) / (d : ℝ)) ^ 2 := by
  intro A
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  have hu_nonDP : u ∈ nonDPSet N d := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
  have hv_nonDP : v ∈ nonDPSet N d := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
  have hv_erase : v ∈ (nonDPSet N d).erase u := Finset.mem_erase.mpr ⟨huv.symm, hv_nonDP⟩
  have huA : u ∉ A := fun h => Finset.notMem_erase u (nonDPSet N d) (Finset.mem_of_mem_erase h)
  have hvA : v ∉ A := Finset.notMem_erase v ((nonDPSet N d).erase u)
  have hAcard : A.card = N - d - 2 := by
    rw [Finset.card_erase_of_mem hv_erase, Finset.card_erase_of_mem hu_nonDP,
      card_nonDPSet (by omega)]
    omega
  -- Express the sum as a cardinality of triples `(g, x, y)`.
  let All := Finset.univ.filter (fun p : (↥A → Fin N) × Fin N × Fin N =>
    p.2.1 ∈ ancOnRestr A p.1 u ∧ p.2.2 ∈ ancOnRestr A p.1 v)
  have hAll_card : (All.card : ℝ) =
      ∑ g : ↥A → Fin N, ((ancOnRestr A g u).card : ℝ) * ((ancOnRestr A g v).card : ℝ) := by
    have hnat : All.card = ∑ g : ↥A → Fin N, (ancOnRestr A g u).card * (ancOnRestr A g v).card := by
      rw [Finset.card_filter]
      have hprod : (Finset.univ : Finset ((↥A → Fin N) × Fin N × Fin N)) =
          Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ) := by
        ext ⟨g, x, y⟩; simp
      rw [hprod, Finset.sum_product]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      rw [Finset.sum_product]
      have h1 : ∀ x : Fin N, ∑ y : Fin N, (if x ∈ ancOnRestr A g u ∧ y ∈ ancOnRestr A g v then 1 else 0) =
          (if x ∈ ancOnRestr A g u then 1 else 0) * (ancOnRestr A g v).card := by
        intro x
        by_cases hx : x ∈ ancOnRestr A g u
        · simp [hx]
        · simp [hx]
      simp_rw [h1, ← Finset.sum_mul, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Nat.cast_id]
    exact_mod_cast hnat
  rw [← hAll_card]
  -- Shared injectivity helper for minimal ancestor paths into `u` and `v`.
  have hmin_pair_inj : ∀ (g : ↥A → Fin N) (x y : Fin N)
      (hx : x ∈ ancOnRestr A g u) (hy : y ∈ ancOnRestr A g v),
      let s := Nat.find (Finset.mem_filter.mp hx).2
      let t := Nat.find (Finset.mem_filter.mp hy).2
      Function.Injective (fun idx : Fin (s + t) =>
        if h : idx.val < s then
          (⟨(extMap g)^[idx.val] x, (Nat.find_spec (Finset.mem_filter.mp hx).2).1 idx.val h⟩ : ↥A)
        else
          ⟨(extMap g)^[idx.val - s] y, (Nat.find_spec (Finset.mem_filter.mp hy).2).1 (idx.val - s) (by omega)⟩) := by
    intro g x y hx hy s t a b hab
    have hspec1 := Nat.find_spec (Finset.mem_filter.mp hx).2
    have hspec2 := Nat.find_spec (Finset.mem_filter.mp hy).2
    have hval := congrArg Subtype.val hab
    dsimp only at hval
    have hsingle_inj : ∀ (z w : Fin N) (hz : z ∈ ancOnRestr A g w),
        let len := Nat.find (Finset.mem_filter.mp hz).2
        ∀ i j : ℕ, i < j → j < len → (extMap g)^[i] z = (extMap g)^[j] z → False := by
      intro z w hz len i j hij hjl heq
      have hsp := Nat.find_spec (Finset.mem_filter.mp hz).2
      apply Nat.find_min (Finset.mem_filter.mp hz).2 (m := len - (j - i)) (by omega)
      refine ⟨fun r hr => ?_, ?_⟩
      · by_cases hri : r < i
        · exact hsp.1 r (by omega)
        · have hrew : (extMap g)^[r] z = (extMap g)^[r + (j - i)] z := by
            have h1 : (extMap g)^[r] z = (extMap g)^[r - i] ((extMap g)^[i] z) := by
              rw [← Function.iterate_add_apply, show r - i + i = r by omega]
            have h2 : (extMap g)^[r + (j - i)] z = (extMap g)^[r - i] ((extMap g)^[j] z) := by
              rw [← Function.iterate_add_apply, show r - i + j = r + (j - i) by omega]
            rw [h1, h2, heq]
          rw [hrew]; exact hsp.1 (r + (j - i)) (by omega)
      · have hrew : (extMap g)^[len - (j - i)] z = (extMap g)^[len] z := by
          have h1 : (extMap g)^[len - (j - i)] z = (extMap g)^[len - j] ((extMap g)^[i] z) := by
            rw [← Function.iterate_add_apply, show len - j + i = len - (j - i) by omega]
          have h2 : (extMap g)^[len] z = (extMap g)^[len - j] ((extMap g)^[j] z) := by
            rw [← Function.iterate_add_apply, show len - j + j = len by omega]
          rw [h1, h2, heq]
        rw [hrew]; exact hsp.2
    have hmem_iter : ∀ (z w : Fin N) (hz : z ∈ ancOnRestr A g w) (i : ℕ),
        i < Nat.find (Finset.mem_filter.mp hz).2 → (extMap g)^[i] z ∈ ancOnRestr A g w := by
      intro z w hz i hi
      have hsp := Nat.find_spec (Finset.mem_filter.mp hz).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.find (Finset.mem_filter.mp hz).2 - i,
        fun r hr => ?_, ?_⟩
      · rw [← Function.iterate_add_apply]; exact hsp.1 (r + i) (by omega)
      · rw [← Function.iterate_add_apply, show Nat.find (Finset.mem_filter.mp hz).2 - i + i =
          Nat.find (Finset.mem_filter.mp hz).2 by omega]; exact hsp.2
    split_ifs at hval with haS hbS hbS
    · by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · exact hsingle_inj x u hx a.val b.val h hbS hval
      · exact hsingle_inj x u hx b.val a.val h haS hval.symm
    · exfalso
      have hmu := hmem_iter x u hx a.val haS
      have hmv := hmem_iter y v hy (b.val - s) (by omega)
      dsimp only at hval
      have hmv' : (extMap g)^[a.val] x ∈ ancOnRestr A g v := by rw [hval]; exact hmv
      exact Finset.disjoint_left.mp (ancOn_disjoint (extMap g) huv huA hvA) hmu hmv'
    · exfalso
      have hmv := hmem_iter y v hy (a.val - s) (by omega)
      have hmu := hmem_iter x u hx b.val hbS
      dsimp only at hval
      have hmv' : (extMap g)^[b.val] x ∈ ancOnRestr A g v := by rw [← hval]; exact hmv
      exact Finset.disjoint_left.mp (ancOn_disjoint (extMap g) huv huA hvA) hmu hmv'
    · by_contra hne
      have hne_sub : a.val - s ≠ b.val - s := by intro h; apply hne; ext; omega
      rcases lt_or_gt_of_ne hne_sub with h | h
      · exact hsingle_inj y v hy (a.val - s) (b.val - s) h (by omega) hval
      · exact hsingle_inj y v hy (b.val - s) (a.val - s) h (by omega) hval.symm
  -- Partition `All` by minimal path lengths `(s, t)` with `s + t ≤ A.card`.
  let Bucket (s t : ℕ) : Finset ((↥A → Fin N) × Fin N × Fin N) :=
    All.filter (fun p =>
      (∃ _ : p.2.1 ∈ ancOnRestr A p.1 u,
        Nat.find (Finset.mem_filter.mp ‹p.2.1 ∈ ancOnRestr A p.1 u›).2 = s) ∧
      (∃ _ : p.2.2 ∈ ancOnRestr A p.1 v,
        Nat.find (Finset.mem_filter.mp ‹p.2.2 ∈ ancOnRestr A p.1 v›).2 = t))
  have hBucket_le : ∀ s t : ℕ, s + t ≤ A.card →
      (Bucket s t).card ≤ A.card ^ (s + t) * N ^ (A.card - (s + t)) := by
    intro s t hst
    let pathOf (p : ↥(Bucket s t)) : Fin (s + t) → ↥A := fun idx =>
      have hpA := (Finset.mem_filter.mp p.2).1
      have h1 := (Finset.mem_filter.mp hpA).2.1
      have h2 := (Finset.mem_filter.mp hpA).2.2
      have hs : Nat.find (Finset.mem_filter.mp h1).2 = s := (Finset.mem_filter.mp p.2).2.1.choose_spec
      have ht : Nat.find (Finset.mem_filter.mp h2).2 = t := (Finset.mem_filter.mp p.2).2.2.choose_spec
      if h : idx.val < s then
        ⟨(extMap p.1.1)^[idx.val] p.1.2.1,
          (Nat.find_spec (Finset.mem_filter.mp h1).2).1 idx.val (by omega)⟩
      else
        ⟨(extMap p.1.1)^[idx.val - s] p.1.2.2,
          (Nat.find_spec (Finset.mem_filter.mp h2).2).1 (idx.val - s) (by omega)⟩
    have hpath_inj : ∀ p : ↥(Bucket s t), Function.Injective (pathOf p) := by
      intro p a b hab
      have hpA := (Finset.mem_filter.mp p.2).1
      have h1 := (Finset.mem_filter.mp hpA).2.1
      have h2 := (Finset.mem_filter.mp hpA).2.2
      have hs : Nat.find (Finset.mem_filter.mp h1).2 = s := (Finset.mem_filter.mp p.2).2.1.choose_spec
      have ht : Nat.find (Finset.mem_filter.mp h2).2 = t := (Finset.mem_filter.mp p.2).2.2.choose_spec
      have hinj := hmin_pair_inj p.1.1 p.1.2.1 p.1.2.2 h1 h2
      have hval := congrArg Subtype.val hab
      dsimp only [pathOf] at hval
      let a' : Fin (Nat.find (Finset.mem_filter.mp h1).2 + Nat.find (Finset.mem_filter.mp h2).2) :=
        ⟨a.val, by omega⟩
      let b' : Fin (Nat.find (Finset.mem_filter.mp h1).2 + Nat.find (Finset.mem_filter.mp h2).2) :=
        ⟨b.val, by omega⟩
      have heq' : (if h : a'.val < Nat.find (Finset.mem_filter.mp h1).2 then
          (⟨(extMap p.1.1)^[a'.val] p.1.2.1, (Nat.find_spec (Finset.mem_filter.mp h1).2).1 a'.val h⟩ : ↥A)
        else ⟨(extMap p.1.1)^[a'.val - Nat.find (Finset.mem_filter.mp h1).2] p.1.2.2,
          (Nat.find_spec (Finset.mem_filter.mp h2).2).1 (a'.val - Nat.find (Finset.mem_filter.mp h1).2) (by omega)⟩) =
        (if h : b'.val < Nat.find (Finset.mem_filter.mp h1).2 then
          (⟨(extMap p.1.1)^[b'.val] p.1.2.1, (Nat.find_spec (Finset.mem_filter.mp h1).2).1 b'.val h⟩ : ↥A)
        else ⟨(extMap p.1.1)^[b'.val - Nat.find (Finset.mem_filter.mp h1).2] p.1.2.2,
          (Nat.find_spec (Finset.mem_filter.mp h2).2).1 (b'.val - Nat.find (Finset.mem_filter.mp h1).2) (by omega)⟩) := by
        apply Subtype.ext
        dsimp only [a', b']
        by_cases haS : a.val < s <;> by_cases hbS : b.val < s
        · have ha' : a.val < Nat.find (Finset.mem_filter.mp h1).2 := by omega
          have hb' : b.val < Nat.find (Finset.mem_filter.mp h1).2 := by omega
          simp only [haS, hbS, ↓reduceDIte] at hval
          simp only [ha', hb', ↓reduceDIte]
          exact hval
        · have ha' : a.val < Nat.find (Finset.mem_filter.mp h1).2 := by omega
          have hb' : ¬ (b.val < Nat.find (Finset.mem_filter.mp h1).2) := by omega
          simp only [haS, hbS, ↓reduceDIte] at hval
          simp only [ha', hb', ↓reduceDIte]
          rw [hs]
          exact hval
        · have ha' : ¬ (a.val < Nat.find (Finset.mem_filter.mp h1).2) := by omega
          have hb' : b.val < Nat.find (Finset.mem_filter.mp h1).2 := by omega
          simp only [haS, hbS, ↓reduceDIte] at hval
          simp only [ha', hb', ↓reduceDIte]
          rw [hs]
          exact hval
        · have ha' : ¬ (a.val < Nat.find (Finset.mem_filter.mp h1).2) := by omega
          have hb' : ¬ (b.val < Nat.find (Finset.mem_filter.mp h1).2) := by omega
          simp only [haS, hbS, ↓reduceDIte] at hval
          simp only [ha', hb', ↓reduceDIte]
          rw [hs]
          exact hval
      have hab' := hinj heq'
      exact Fin.ext (by simpa [a', b'] using congrArg Fin.val hab')
    -- Fiber over `pathOf`: each injective path determines `x, y` and `g` on `Im(path)` (`s + t` vertices).
    let fib (q : Fin (s + t) → ↥A) : Finset ↥(Bucket s t) :=
      Finset.univ.filter (fun p => pathOf p = q)
    have hfib_le : ∀ q : Fin (s + t) → ↥A, (fib q).card ≤ N ^ (A.card - (s + t)) := by
      intro q
      by_cases hne : (fib q).Nonempty
      · obtain ⟨p₀, hp₀⟩ := hne
        have hq_inj : Function.Injective q := by
          rw [← (Finset.mem_filter.mp hp₀).2]; exact hpath_inj p₀
        let Im : Finset ↥A := Finset.univ.image q
        have hIm_card : Im.card = s + t := by
          rw [Finset.card_image_of_injective _ hq_inj, Finset.card_univ, Fintype.card_fin]
        let res : ↥(fib q) → (↥(Finset.univ \ Im) → Fin N) := fun p z => p.1.1.1 z.1
        have hres_inj : Function.Injective res := by
          intro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
          have hq₁ : pathOf p₁ = q := (Finset.mem_filter.mp hp₁).2
          have hq₂ : pathOf p₂ = q := (Finset.mem_filter.mp hp₂).2
          have hxy : ∀ (p : ↥(Bucket s t)), pathOf p = q →
              p.1.2.1 = (if h : 0 < s then (q ⟨0, by omega⟩).1 else u) ∧
              p.1.2.2 = (if h : 0 < t then (q ⟨s, by omega⟩).1 else v) ∧
              ∀ idx : Fin (s + t), p.1.1 (q idx) =
                if h1 : idx.val + 1 < s then (q ⟨idx.val + 1, by omega⟩).1
                else if h2 : idx.val + 1 = s then u
                else if h3 : idx.val + 1 < s + t then (q ⟨idx.val + 1, by omega⟩).1
                else v := by
            intro p hqp
            have hpA := (Finset.mem_filter.mp p.2).1
            have h1 := (Finset.mem_filter.mp hpA).2.1
            have h2 := (Finset.mem_filter.mp hpA).2.2
            have hs : Nat.find (Finset.mem_filter.mp h1).2 = s := (Finset.mem_filter.mp p.2).2.1.choose_spec
            have ht : Nat.find (Finset.mem_filter.mp h2).2 = t := (Finset.mem_filter.mp p.2).2.2.choose_spec
            have hspec1 := Nat.find_spec (Finset.mem_filter.mp h1).2
            have hspec2 := Nat.find_spec (Finset.mem_filter.mp h2).2
            have hq_lt : ∀ (idx : Fin (s + t)), idx.val < s →
                (q idx).1 = (extMap p.1.1)^[idx.val] p.1.2.1 := by
              intro idx hlt
              have h := congrArg Subtype.val (congrFun hqp.symm idx)
              dsimp only [pathOf] at h
              simp only [hlt, ↓reduceDIte] at h
              exact h
            have hq_ge : ∀ (idx : Fin (s + t)), ¬ (idx.val < s) →
                (q idx).1 = (extMap p.1.1)^[idx.val - s] p.1.2.2 := by
              intro idx hge
              have h := congrArg Subtype.val (congrFun hqp.symm idx)
              dsimp only [pathOf] at h
              simp only [hge, ↓reduceDIte] at h
              exact h
            have hu_end : (extMap p.1.1)^[s] p.1.2.1 = u := by
              have h := hspec1.2; rw [hs] at h; exact h
            have hv_end : (extMap p.1.1)^[t] p.1.2.2 = v := by
              have h := hspec2.2; rw [ht] at h; exact h
            refine ⟨?_, ?_, ?_⟩
            · split_ifs with hs0
              · exact (hq_lt ⟨0, by omega⟩ hs0).symm
              · have hs_eq : s = 0 := by omega
                simpa [hs_eq] using hu_end
            · split_ifs with ht0
              · have h := hq_ge ⟨s, by omega⟩ (lt_irrefl s)
                simpa using h.symm
              · have ht_eq : t = 0 := by omega
                simpa [ht_eq] using hv_end
            · intro idx
              have hg_ext : p.1.1 (q idx) = extMap p.1.1 (q idx).1 := by
                simp [extMap, (q idx).2]
              rw [hg_ext]
              split_ifs with h1' h2' h3'
              · rw [hq_lt idx (by omega), ← Function.iterate_succ_apply' (extMap p.1.1) idx.val p.1.2.1]
                exact (hq_lt ⟨idx.val + 1, by omega⟩ h1').symm
              · rw [hq_lt idx (by omega), ← Function.iterate_succ_apply' (extMap p.1.1) idx.val p.1.2.1,
                  Nat.succ_eq_add_one, h2']
                exact hu_end
              · have hge : ¬ (idx.val < s) := by omega
                have hge1 : ¬ (idx.val + 1 < s) := by omega
                rw [hq_ge idx hge, ← Function.iterate_succ_apply' (extMap p.1.1) (idx.val - s) p.1.2.2]
                have hnext := (hq_ge ⟨idx.val + 1, by omega⟩ hge1).symm
                simpa [show idx.val + 1 - s = idx.val - s + 1 by omega] using hnext
              · have hge : ¬ (idx.val < s) := by omega
                rw [hq_ge idx hge, ← Function.iterate_succ_apply' (extMap p.1.1) (idx.val - s) p.1.2.2,
                  Nat.succ_eq_add_one, show idx.val - s + 1 = t by omega]
                exact hv_end
          obtain ⟨hx₁, hy₁, hg₁⟩ := hxy p₁ hq₁
          obtain ⟨hx₂, hy₂, hg₂⟩ := hxy p₂ hq₂
          apply Subtype.ext; apply Subtype.ext; apply Prod.ext
          · funext z; dsimp only
            by_cases hz : z ∈ Im
            · obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hz
              exact (hg₁ idx).trans (hg₂ idx).symm
            · exact congrFun heq ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩⟩
          · exact Prod.ext (hx₁.trans hx₂.symm) (hy₁.trans hy₂.symm)
        have hle := Fintype.card_le_of_injective res hres_inj
        rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
          Finset.card_sdiff_of_subset (Finset.subset_univ Im), Finset.card_univ, Fintype.card_coe,
          hIm_card] at hle
        exact hle
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    calc (Bucket s t).card
        = (Finset.univ : Finset ↥(Bucket s t)).card := (Fintype.card_coe _).symm
      _ = ∑ q : Fin (s + t) → ↥A, (fib q).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext p; simp [fib]
          · intro q₁ _ q₂ _ hne
            show Disjoint (fib q₁) (fib q₂)
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
      _ ≤ ∑ _q : Fin (s + t) → ↥A, N ^ (A.card - (s + t)) :=
          Finset.sum_le_sum (fun q _ => hfib_le q)
      _ = A.card ^ (s + t) * N ^ (A.card - (s + t)) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_coe]
  -- Every `(g, x, y) ∈ All` lands in `Bucket s t` with `s + t ≤ A.card`.
  have hcov_All : All ⊆ ((Finset.range (A.card + 1) ×ˢ Finset.range (A.card + 1)).filter
      (fun st => st.1 + st.2 ≤ A.card)).biUnion (fun st => Bucket st.1 st.2) := by
    intro p hp
    have h1 := (Finset.mem_filter.mp hp).2.1
    have h2 := (Finset.mem_filter.mp hp).2.2
    let s := Nat.find (Finset.mem_filter.mp h1).2
    let t := Nat.find (Finset.mem_filter.mp h2).2
    have hpinj := hmin_pair_inj p.1 p.2.1 p.2.2 h1 h2
    have hst : s + t ≤ A.card := by
      have := Fintype.card_le_of_injective _ hpinj
      rwa [Fintype.card_fin, Fintype.card_coe] at this
    refine Finset.mem_biUnion.mpr ⟨(s, t), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hst⟩,
      Finset.mem_filter.mpr ⟨hp, ⟨h1, rfl⟩, ⟨h2, rfl⟩⟩⟩
  have hAll_le : All.card ≤
      ∑ st ∈ (Finset.range (A.card + 1) ×ˢ Finset.range (A.card + 1)).filter
        (fun st => st.1 + st.2 ≤ A.card), A.card ^ (st.1 + st.2) * N ^ (A.card - (st.1 + st.2)) := by
    calc All.card
        ≤ (((Finset.range (A.card + 1) ×ˢ Finset.range (A.card + 1)).filter
            (fun st => st.1 + st.2 ≤ A.card)).biUnion (fun st => Bucket st.1 st.2)).card :=
          Finset.card_le_card hcov_All
      _ ≤ ∑ st ∈ (Finset.range (A.card + 1) ×ˢ Finset.range (A.card + 1)).filter
            (fun st => st.1 + st.2 ≤ A.card), (Bucket st.1 st.2).card := Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum (fun st hst => hBucket_le st.1 st.2 (Finset.mem_filter.mp hst).2)
  have hAll_real : (All.card : ℝ) ≤
      ∑ st ∈ (Finset.range (A.card + 1) ×ˢ Finset.range (A.card + 1)).filter
        (fun st => st.1 + st.2 ≤ A.card),
        (A.card : ℝ) ^ (st.1 + st.2) * (N : ℝ) ^ (A.card - (st.1 + st.2)) := by
    exact_mod_cast hAll_le
  refine le_trans (div_le_div_of_nonneg_right hAll_real (by positivity)) ?_
  rw [Finset.sum_div]
  have hr_eq : 1 - (d : ℝ) / (N : ℝ) = ((N - d : ℕ) : ℝ) / (N : ℝ) := by
    rw [Nat.cast_sub (by omega)]; field_simp [hNpos.ne']
  have hr0 : 0 ≤ 1 - (d : ℝ) / (N : ℝ) := by rw [hr_eq]; positivity
  have hterm_le : ∀ st ∈ (Finset.range (A.card + 1) ×ˢ Finset.range (A.card + 1)).filter
      (fun st => st.1 + st.2 ≤ A.card),
      (A.card : ℝ) ^ (st.1 + st.2) * (N : ℝ) ^ (A.card - (st.1 + st.2)) / (N : ℝ) ^ A.card ≤
        (1 - (d : ℝ) / (N : ℝ)) ^ st.1 * (1 - (d : ℝ) / (N : ℝ)) ^ st.2 := by
    intro st hst
    have hle : st.1 + st.2 ≤ A.card := (Finset.mem_filter.mp hst).2
    rw [← pow_add, hr_eq, div_pow]
    have hpow : (N : ℝ) ^ A.card = (N : ℝ) ^ (st.1 + st.2) * (N : ℝ) ^ (A.card - (st.1 + st.2)) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    have hAle : (A.card : ℝ) ≤ ((N - d : ℕ) : ℝ) := by
      exact_mod_cast (show A.card ≤ N - d by omega)
    have hnum : (A.card : ℝ) ^ (st.1 + st.2) ≤ ((N - d : ℕ) : ℝ) ^ (st.1 + st.2) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hAle _
    have hcancel : (A.card : ℝ) ^ (st.1 + st.2) * (N : ℝ) ^ (A.card - (st.1 + st.2)) /
        ((N : ℝ) ^ (st.1 + st.2) * (N : ℝ) ^ (A.card - (st.1 + st.2))) =
        (A.card : ℝ) ^ (st.1 + st.2) / (N : ℝ) ^ (st.1 + st.2) := by
      field_simp [hNpos.ne']
    rw [hcancel]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  calc ∑ st ∈ (Finset.range (A.card + 1) ×ˢ Finset.range (A.card + 1)).filter
          (fun st => st.1 + st.2 ≤ A.card),
          (A.card : ℝ) ^ (st.1 + st.2) * (N : ℝ) ^ (A.card - (st.1 + st.2)) / (N : ℝ) ^ A.card
      ≤ ∑ st ∈ (Finset.range (A.card + 1) ×ˢ Finset.range (A.card + 1)).filter
          (fun st => st.1 + st.2 ≤ A.card),
          (1 - (d : ℝ) / (N : ℝ)) ^ st.1 * (1 - (d : ℝ) / (N : ℝ)) ^ st.2 :=
        Finset.sum_le_sum hterm_le
    _ ≤ ∑ st ∈ Finset.range (A.card + 1) ×ˢ Finset.range (A.card + 1),
          (1 - (d : ℝ) / (N : ℝ)) ^ st.1 * (1 - (d : ℝ) / (N : ℝ)) ^ st.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ = (∑ s ∈ Finset.range (A.card + 1), (1 - (d : ℝ) / (N : ℝ)) ^ s) ^ 2 := by
        rw [Finset.sum_product, sq, Finset.sum_mul_sum]
    _ ≤ ((N : ℝ) / (d : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => pow_nonneg hr0 _))
          (geom_sum_one_sub_le hd1 (by omega) (A.card + 1)) 2

/-- Conditional expectation of `|step1Anc d f u v| * |step1Anc d f v u|` on `Fcol` is bounded by
`2 * (N / d)^2` under `4 * d ≤ N`. -/
lemma expect_step1Anc_prod_Fcol_le {N d : ℕ} (hd1 : 1 ≤ d) (hd_hi : 4 * d ≤ N)
    {u v : Fin N} (huv : u ≠ v) (hu : d ≤ u.val) (hv : d ≤ v.val) :
    let Fcol := Finset.univ.filter (fun f : Fin N → Fin N => f u = f v)
    (∑ f ∈ Fcol, ((step1Anc d f u v).card : ℝ) * ((step1Anc d f v u).card : ℝ)) /
      (Fcol.card : ℝ) ≤ 2 * ((N : ℝ) / (d : ℝ)) ^ 2 := by
  intro Fcol
  have hN1 : 1 ≤ N := by omega
  have hdN2 : d + 2 ≤ N := by omega
  have hdN : d ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let A : Finset (Fin N) := ((nonDPSet N d).erase u).erase v
  let D : Finset (Fin N) := dpSet N d
  have hDcard : D.card = d := card_dpSet hdN
  have hu_nonDP : u ∈ nonDPSet N d := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
  have hv_nonDP : v ∈ nonDPSet N d := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
  have hv_erase : v ∈ (nonDPSet N d).erase u := Finset.mem_erase.mpr ⟨huv.symm, hv_nonDP⟩
  have huA : u ∉ A := fun h => Finset.notMem_erase u (nonDPSet N d) (Finset.mem_of_mem_erase h)
  have hvA : v ∉ A := Finset.notMem_erase v ((nonDPSet N d).erase u)
  have hAcard : A.card = N - d - 2 := by
    rw [Finset.card_erase_of_mem hv_erase, Finset.card_erase_of_mem hu_nonDP, card_nonDPSet hdN]
    omega
  -- Equivalence `Fcol ≃ (↥A → Fin N) × (↥D → Fin N) × Fin N` (where the last coord is `f u = f v`).
  let e : ↥Fcol ≃ (↥A → Fin N) × (↥D → Fin N) × Fin N :=
    { toFun := fun ⟨f, _⟩ => (fun x => f x.1, fun x => f x.1, f u)
      invFun := fun ⟨g, h, y⟩ =>
        ⟨fun x =>
          if hxA : x ∈ A then g ⟨x, hxA⟩
          else if hxD : x ∈ D then h ⟨x, hxD⟩
          else y,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have huD : u ∉ D := by simp [D, dpSet]; omega
            have hvD : v ∉ D := by simp [D, dpSet]; omega
            simp [huA, hvA, huD, hvD]⟩⟩
      left_inv := fun ⟨f, hf⟩ => by
        have hfuv : f u = f v := (Finset.mem_filter.mp hf).2
        apply Subtype.ext; funext x
        by_cases hxA : x ∈ A
        · simp [hxA]
        · by_cases hxD : x ∈ D
          · simp [hxA, hxD]
          · simp only [hxA, hxD, dite_false]
            have hxu_or_v : x = u ∨ x = v := by
              simp only [A, D, nonDPSet, dpSet, Finset.mem_erase, Finset.mem_filter,
                Finset.mem_univ, true_and, not_and, not_lt] at hxA hxD
              by_cases hxv : x = v
              · exact Or.inr hxv
              · by_cases hxu : x = u
                · exact Or.inl hxu
                · exact absurd (hxA hxv hxu) (not_not.mpr hxD)
            rcases hxu_or_v with rfl | rfl
            · rfl
            · exact hfuv
      right_inv := fun ⟨g, h, y⟩ => by
        apply Prod.ext
        · funext ⟨x, hxA⟩; simp [hxA]
        · apply Prod.ext
          · funext ⟨x, hxD⟩
            have hxA : x ∉ A := by
              intro hA
              have h1 : d ≤ x.val :=
                (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA))).2
              have h2 : x.val < d := (Finset.mem_filter.mp hxD).2
              omega
            simp [hxA, hxD]
          · have huD : u ∉ D := by simp [D, dpSet]; omega
            simp [huA, huD] }
  -- Express `|step1Anc|` in terms of `(g, h)` for any `f = e.symm (g, h, y)`.
  have hstep_card : ∀ (g : ↥A → Fin N) (h : ↥D → Fin N) (y : Fin N),
      let f := (e.symm (g, h, y)).1
      ((step1Anc d f u v).card : ℝ) =
        ((ancOnRestr A g u).card : ℝ) + ∑ z : ↥D, (if h z ∈ ancOnRestr A g u then (1 : ℝ) else 0) ∧
      ((step1Anc d f v u).card : ℝ) =
        ((ancOnRestr A g v).card : ℝ) + ∑ z : ↥D, (if h z ∈ ancOnRestr A g v then (1 : ℝ) else 0) := by
    intro g h y f
    have hfg : (fun x : ↥A => f x.1) = g := by funext ⟨x, hx⟩; simp [f, e, hx]
    have hfh : ∀ z : ↥D, f z.1 = h z := by
      intro ⟨x, hxD⟩
      have hxA : x ∉ A := by
        intro hA
        have h1 : d ≤ x.val :=
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA))).2
        have h2 : x.val < d := (Finset.mem_filter.mp hxD).2
        omega
      simp [f, e, hxA, hxD]
    have hb1 : branchAnc d f u v = ancOnRestr A g u := by
      rw [branchAnc_eq_ancOn, ancOn_eq_ancOnRestr, hfg]
    have hb2 : branchAnc d f v u = ancOnRestr A g v := by
      rw [branchAnc_eq_ancOn, Finset.erase_right_comm, ancOn_eq_ancOnRestr, hfg]
    have hdisj1 : Disjoint (ancOnRestr A g u) (D.filter (fun x => f x ∈ ancOnRestr A g u)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxd : x.val < d := (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).2
      by_cases hxu : x = u
      · subst hxu; omega
      · have hxA : x ∈ A := ancOnRestr_erase_subset A g u (Finset.mem_erase.mpr ⟨hxu, hx1⟩)
        have h1 : d ≤ x.val :=
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxA))).2
        omega
    have hdisj2 : Disjoint (ancOnRestr A g v) (D.filter (fun x => f x ∈ ancOnRestr A g v)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxd : x.val < d := (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).2
      by_cases hxv : x = v
      · subst hxv; omega
      · have hxA : x ∈ A := ancOnRestr_erase_subset A g v (Finset.mem_erase.mpr ⟨hxv, hx1⟩)
        have h1 : d ≤ x.val :=
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxA))).2
        omega
    have hsum_filt : ∀ B : Finset (Fin N),
        ((D.filter (fun x => f x ∈ B)).card : ℝ) = ∑ z : ↥D, (if h z ∈ B then (1 : ℝ) else 0) := by
      intro B
      rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_attach D]
      change ∑ z : ↥D, ((if f z.1 ∈ B then 1 else 0 : ℕ) : ℝ) = _
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [hfh z]; split_ifs <;> simp
    constructor
    · unfold step1Anc
      rw [hb1, Finset.card_union_of_disjoint hdisj1, Nat.cast_add, hsum_filt]
    · unfold step1Anc
      rw [hb2, Finset.card_union_of_disjoint hdisj2, Nat.cast_add, hsum_filt]
  -- Average over `h : ↥D → Fin N` for fixed disjoint `B₁, B₂`.
  have havg_h : ∀ (B₁ B₂ : Finset (Fin N)), Disjoint B₁ B₂ →
      ∑ h : ↥D → Fin N,
        ((B₁.card : ℝ) + ∑ z : ↥D, (if h z ∈ B₁ then (1 : ℝ) else 0)) *
        ((B₂.card : ℝ) + ∑ z : ↥D, (if h z ∈ B₂ then (1 : ℝ) else 0)) ≤
        (N : ℝ) ^ d * (2 * (B₁.card : ℝ) * (B₂.card : ℝ)) := by
    intro B₁ B₂ hdisjB
    have hcoord1 : ∀ (B : Finset (Fin N)) (z : ↥D),
        ∑ h : ↥D → Fin N, (if h z ∈ B then (1 : ℝ) else 0) = (N : ℝ) ^ (d - 1) * (B.card : ℝ) := by
      intro B z
      let e1 : (↥D → Fin N) ≃ Fin N × ({w : ↥D // w ≠ z} → Fin N) :=
        { toFun := fun h => (h z, fun w => h w.1)
          invFun := fun p w => if hw : w = z then p.1 else p.2 ⟨w, hw⟩
          left_inv := fun h => by funext w; by_cases hw : w = z <;> simp [hw]
          right_inv := fun ⟨x, r⟩ => by
            apply Prod.ext
            · simp
            · funext ⟨w, hw⟩; simp [hw] }
      rw [Fintype.sum_equiv e1 (fun h => if h z ∈ B then (1 : ℝ) else 0)
        (fun p => if p.1 ∈ B then (1 : ℝ) else 0) (fun _ => rfl),
        Fintype.sum_prod_type]
      change ∑ x : Fin N, ∑ _y : ({w : ↥D // w ≠ z} → Fin N), (if x ∈ B then (1 : ℝ) else 0) = _
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      have hcard_rest : Fintype.card ({w : ↥D // w ≠ z} → Fin N) = N ^ (d - 1) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
          Fintype.card_subtype_eq, Fintype.card_coe, hDcard]
      rw [hcard_rest, Nat.cast_pow, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    have hcoord2 : ∀ (z₁ z₂ : ↥D), z₁ ≠ z₂ →
        ∑ h : ↥D → Fin N, (if h z₁ ∈ B₁ then (1 : ℝ) else 0) * (if h z₂ ∈ B₂ then (1 : ℝ) else 0) =
          (N : ℝ) ^ (d - 2) * (B₁.card : ℝ) * (B₂.card : ℝ) := by
      intro z₁ z₂ hne
      let e2 : (↥D → Fin N) ≃ (Fin N × Fin N) × ({w : ↥D // w ≠ z₁ ∧ w ≠ z₂} → Fin N) :=
        { toFun := fun h => ((h z₁, h z₂), fun w => h w.1)
          invFun := fun p w =>
            if hw1 : w = z₁ then p.1.1
            else if hw2 : w = z₂ then p.1.2
            else p.2 ⟨w, hw1, hw2⟩
          left_inv := fun h => by
            funext w
            by_cases hw1 : w = z₁
            · subst hw1; simp
            · by_cases hw2 : w = z₂
              · subst hw2; simp [hw1]
              · simp [hw1, hw2]
          right_inv := fun ⟨⟨x₁, x₂⟩, r⟩ => by
            apply Prod.ext
            · apply Prod.ext
              · simp
              · simp [hne.symm]
            · funext ⟨w, hw1, hw2⟩; simp [hw1, hw2] }
      rw [Fintype.sum_equiv e2
        (fun h => (if h z₁ ∈ B₁ then (1 : ℝ) else 0) * (if h z₂ ∈ B₂ then (1 : ℝ) else 0))
        (fun p => (if p.1.1 ∈ B₁ then (1 : ℝ) else 0) * (if p.1.2 ∈ B₂ then (1 : ℝ) else 0))
        (fun _ => rfl), Fintype.sum_prod_type]
      change ∑ xy : Fin N × Fin N, ∑ _r : ({w : ↥D // w ≠ z₁ ∧ w ≠ z₂} → Fin N),
        (if xy.1 ∈ B₁ then (1 : ℝ) else 0) * (if xy.2 ∈ B₂ then (1 : ℝ) else 0) = _
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      have hcard_rest : Fintype.card ({w : ↥D // w ≠ z₁ ∧ w ≠ z₂} → Fin N) = N ^ (d - 2) := by
        rw [Fintype.card_fun, Fintype.card_fin]
        congr 1
        have hS : (Finset.univ.filter (fun w : ↥D => w ≠ z₁ ∧ w ≠ z₂)) =
            (Finset.univ.erase z₁).erase z₂ := by
          ext w; simp [and_comm]
        rw [Fintype.card_subtype, hS,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ z₂⟩),
          Finset.card_erase_of_mem (Finset.mem_univ z₁), Finset.card_univ, Fintype.card_coe, hDcard]
        omega
      have hxy_sum : (∑ x : Fin N, ∑ y : Fin N,
          (if x ∈ B₁ then (1 : ℝ) else 0) * (if y ∈ B₂ then (1 : ℝ) else 0)) =
          (B₁.card : ℝ) * (B₂.card : ℝ) := by
        rw [← Finset.sum_mul_sum, Finset.sum_boole, Finset.sum_boole,
          Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
          Finset.univ_inter, Finset.univ_inter]
      rw [hcard_rest, Nat.cast_pow, Fintype.sum_prod_type]
      calc (N : ℝ) ^ (d - 2) * ∑ x : Fin N, ∑ y : Fin N,
            (if (x, y).1 ∈ B₁ then (1 : ℝ) else 0) * (if (x, y).2 ∈ B₂ then (1 : ℝ) else 0)
          = (N : ℝ) ^ (d - 2) * ∑ x : Fin N, ∑ y : Fin N,
            (if x ∈ B₁ then (1 : ℝ) else 0) * (if y ∈ B₂ then (1 : ℝ) else 0) := rfl
        _ = (N : ℝ) ^ (d - 2) * ((B₁.card : ℝ) * (B₂.card : ℝ)) := by rw [hxy_sum]
        _ = (N : ℝ) ^ (d - 2) * (B₁.card : ℝ) * (B₂.card : ℝ) := by ring
    -- Expand the product and evaluate all 4 terms.
    have hexpand : ∀ h : ↥D → Fin N,
        ((B₁.card : ℝ) + ∑ z : ↥D, (if h z ∈ B₁ then (1 : ℝ) else 0)) *
        ((B₂.card : ℝ) + ∑ z : ↥D, (if h z ∈ B₂ then (1 : ℝ) else 0)) =
        (B₁.card : ℝ) * (B₂.card : ℝ) +
        (B₁.card : ℝ) * (∑ z : ↥D, (if h z ∈ B₂ then (1 : ℝ) else 0)) +
        (B₂.card : ℝ) * (∑ z : ↥D, (if h z ∈ B₁ then (1 : ℝ) else 0)) +
        ∑ z₁ : ↥D, ∑ z₂ : ↥D,
          (if h z₁ ∈ B₁ then (1 : ℝ) else 0) * (if h z₂ ∈ B₂ then (1 : ℝ) else 0) := by
      intro h
      rw [← Finset.sum_mul_sum]
      ring
    simp_rw [hexpand, Finset.sum_add_distrib]
    have hT0 : ∑ _h : ↥D → Fin N, (B₁.card : ℝ) * (B₂.card : ℝ) =
        (N : ℝ) ^ d * ((B₁.card : ℝ) * (B₂.card : ℝ)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_coe, hDcard, nsmul_eq_mul, Nat.cast_pow]
    have hT1 : ∑ h : ↥D → Fin N, (B₁.card : ℝ) * ∑ z : ↥D, (if h z ∈ B₂ then (1 : ℝ) else 0) =
        (N : ℝ) ^ (d - 1) * (d : ℝ) * ((B₁.card : ℝ) * (B₂.card : ℝ)) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [hcoord1 B₂, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hDcard,
        nsmul_eq_mul]
      ring
    have hT2 : ∑ h : ↥D → Fin N, (B₂.card : ℝ) * ∑ z : ↥D, (if h z ∈ B₁ then (1 : ℝ) else 0) =
        (N : ℝ) ^ (d - 1) * (d : ℝ) * ((B₁.card : ℝ) * (B₂.card : ℝ)) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [hcoord1 B₁, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hDcard,
        nsmul_eq_mul]
      ring
    have hT3 : ∑ h : ↥D → Fin N, ∑ z₁ : ↥D, ∑ z₂ : ↥D,
          (if h z₁ ∈ B₁ then (1 : ℝ) else 0) * (if h z₂ ∈ B₂ then (1 : ℝ) else 0) ≤
        (N : ℝ) ^ d * ((d : ℝ) / (N : ℝ)) ^ 2 * ((B₁.card : ℝ) * (B₂.card : ℝ)) := by
      rw [Finset.sum_comm]
      have hinner : ∀ z₁ : ↥D,
          ∑ h : ↥D → Fin N, ∑ z₂ : ↥D,
            (if h z₁ ∈ B₁ then (1 : ℝ) else 0) * (if h z₂ ∈ B₂ then (1 : ℝ) else 0) =
          ((d - 1 : ℕ) : ℝ) * ((N : ℝ) ^ (d - 2) * (B₁.card : ℝ) * (B₂.card : ℝ)) := by
        intro z₁
        rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ z₁)]
        have hdiag : ∑ h : ↥D → Fin N,
            (if h z₁ ∈ B₁ then (1 : ℝ) else 0) * (if h z₁ ∈ B₂ then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero (fun h _ => ?_)
          by_cases h1 : h z₁ ∈ B₁
          · have h2 : h z₁ ∉ B₂ := Finset.disjoint_left.mp hdisjB h1
            simp [h1, h2]
          · simp [h1]
        rw [hdiag, zero_add]
        have hoff : ∀ z₂ ∈ Finset.univ.erase z₁,
            ∑ h : ↥D → Fin N,
              (if h z₁ ∈ B₁ then (1 : ℝ) else 0) * (if h z₂ ∈ B₂ then (1 : ℝ) else 0) =
              (N : ℝ) ^ (d - 2) * (B₁.card : ℝ) * (B₂.card : ℝ) := by
          intro z₂ hz₂
          exact hcoord2 z₁ z₂ (Finset.mem_erase.mp hz₂).1.symm
        rw [Finset.sum_congr rfl hoff, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z₁),
          Finset.card_univ, Fintype.card_coe, hDcard, nsmul_eq_mul]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hDcard, nsmul_eq_mul]
      by_cases hd2 : 2 ≤ d
      · have hpow : (N : ℝ) ^ d * ((d : ℝ) / (N : ℝ)) ^ 2 = (d : ℝ) * (d : ℝ) * (N : ℝ) ^ (d - 2) := by
          have hd_eq : (N : ℝ) ^ d = (N : ℝ) ^ (d - 2) * (N : ℝ) ^ 2 := by
            rw [← pow_add]; congr 1; omega
          rw [hd_eq]; field_simp [hNpos.ne']
        rw [hpow]
        have hdle : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
        have hnn : 0 ≤ (d : ℝ) * ((N : ℝ) ^ (d - 2) * (B₁.card : ℝ) * (B₂.card : ℝ)) := by positivity
        nlinarith
      · have hd_eq1 : d = 1 := by omega
        subst hd_eq1
        simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero]
        positivity
    rw [hT0, hT1, hT2]
    have hpow1 : (N : ℝ) ^ (d - 1) * (d : ℝ) = (N : ℝ) ^ d * ((d : ℝ) / (N : ℝ)) := by
      have : (N : ℝ) ^ d = (N : ℝ) ^ (d - 1) * (N : ℝ) := by rw [← pow_succ]; congr 1; omega
      rw [this]; field_simp [hNpos.ne']
    rw [hpow1]
    have hratio : (d : ℝ) / (N : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hNpos (by norm_num)]
      exact_mod_cast (show d * 4 ≤ 1 * N by omega)
    have hfactor : 1 + 2 * ((d : ℝ) / (N : ℝ)) + ((d : ℝ) / (N : ℝ)) ^ 2 ≤ 2 := by
      nlinarith [div_nonneg (Nat.cast_nonneg d) hNpos.le]
    have hbase : 0 ≤ (N : ℝ) ^ d * ((B₁.card : ℝ) * (B₂.card : ℝ)) := by positivity
    nlinarith
  -- Sum over `Fcol ≃ (↥A → Fin N) × (↥D → Fin N) × Fin N`.
  have hsum_Fcol : ∑ f ∈ Fcol, ((step1Anc d f u v).card : ℝ) * ((step1Anc d f v u).card : ℝ) ≤
      (N : ℝ) ^ (d + 1) * (2 * ∑ g : ↥A → Fin N, ((ancOnRestr A g u).card : ℝ) * ((ancOnRestr A g v).card : ℝ)) := by
    rw [← Finset.sum_attach Fcol]
    change ∑ f : ↥Fcol, ((step1Anc d f.1 u v).card : ℝ) * ((step1Anc d f.1 v u).card : ℝ) ≤ _
    rw [Fintype.sum_equiv e _
      (fun p => ((step1Anc d (e.symm p).1 u v).card : ℝ) * ((step1Anc d (e.symm p).1 v u).card : ℝ))
      (fun f => by rw [e.symm_apply_apply])]
    rw [Fintype.sum_prod_type]
    have hper_g : ∀ g : ↥A → Fin N,
        ∑ p : (↥D → Fin N) × Fin N,
          ((step1Anc d (e.symm (g, p)).1 u v).card : ℝ) * ((step1Anc d (e.symm (g, p)).1 v u).card : ℝ) ≤
          (N : ℝ) ^ (d + 1) * (2 * ((ancOnRestr A g u).card : ℝ) * ((ancOnRestr A g v).card : ℝ)) := by
      intro g
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hper_y : ∀ y : Fin N,
          ∑ h : ↥D → Fin N,
            ((step1Anc d (e.symm (g, h, y)).1 u v).card : ℝ) * ((step1Anc d (e.symm (g, h, y)).1 v u).card : ℝ) ≤
            (N : ℝ) ^ d * (2 * ((ancOnRestr A g u).card : ℝ) * ((ancOnRestr A g v).card : ℝ)) := by
        intro y
        have hrew : ∀ h : ↥D → Fin N,
            ((step1Anc d (e.symm (g, h, y)).1 u v).card : ℝ) *
              ((step1Anc d (e.symm (g, h, y)).1 v u).card : ℝ) =
            (((ancOnRestr A g u).card : ℝ) + ∑ z : ↥D, (if h z ∈ ancOnRestr A g u then (1 : ℝ) else 0)) *
            (((ancOnRestr A g v).card : ℝ) + ∑ z : ↥D, (if h z ∈ ancOnRestr A g v then (1 : ℝ) else 0)) := by
          intro h
          have hc := hstep_card g h y
          rw [hc.1, hc.2]
        simp_rw [hrew]
        exact havg_h (ancOnRestr A g u) (ancOnRestr A g v) (ancOn_disjoint (extMap g) huv huA hvA)
      calc ∑ y : Fin N, ∑ h : ↥D → Fin N, _
          ≤ ∑ _y : Fin N, (N : ℝ) ^ d * (2 * ((ancOnRestr A g u).card : ℝ) * ((ancOnRestr A g v).card : ℝ)) :=
            Finset.sum_le_sum (fun y _ => hper_y y)
        _ = (N : ℝ) * ((N : ℝ) ^ d * (2 * ((ancOnRestr A g u).card : ℝ) * ((ancOnRestr A g v).card : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (N : ℝ) ^ (d + 1) * (2 * ((ancOnRestr A g u).card : ℝ) * ((ancOnRestr A g v).card : ℝ)) := by
            rw [pow_succ]; ring
    calc ∑ g : ↥A → Fin N, ∑ p : (↥D → Fin N) × Fin N, _
        ≤ ∑ g : ↥A → Fin N,
            (N : ℝ) ^ (d + 1) * (2 * ((ancOnRestr A g u).card : ℝ) * ((ancOnRestr A g v).card : ℝ)) :=
          Finset.sum_le_sum (fun g _ => hper_g g)
      _ = (N : ℝ) ^ (d + 1) * (2 * ∑ g : ↥A → Fin N,
            ((ancOnRestr A g u).card : ℝ) * ((ancOnRestr A g v).card : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun g _ => by ring)
  rw [card_Fcol_eq huv, Nat.cast_pow]
  have hpow_Fcol : (N : ℝ) ^ (N - 1) = (N : ℝ) ^ (d + 1) * (N : ℝ) ^ A.card := by
    rw [← pow_add, hAcard]; congr 1; omega
  set S_g : ℝ := ∑ g : ↥A → Fin N, ((ancOnRestr A g u).card : ℝ) * ((ancOnRestr A g v).card : ℝ)
  calc (∑ f ∈ Fcol, ((step1Anc d f u v).card : ℝ) * ((step1Anc d f v u).card : ℝ)) / (N : ℝ) ^ (N - 1)
      ≤ ((N : ℝ) ^ (d + 1) * (2 * S_g)) / ((N : ℝ) ^ (d + 1) * (N : ℝ) ^ A.card) := by
        rw [← hpow_Fcol]
        exact div_le_div_of_nonneg_right hsum_Fcol (by positivity)
    _ = 2 * (S_g / (N : ℝ) ^ A.card) := by
        field_simp [hNpos.ne']
    _ ≤ 2 * ((N : ℝ) / (d : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (expect_branchAnc_prod_le hd1 hdN2 huv hu hv) (by norm_num)

/-- **Theorem 5 (conjunct 2).** Finite-`N` upper bound `pGold ≤ 2 w (w + 2 K₂) / d^2`. -/
theorem sfp_pGold_upper_bound {N d L w K₂ : ℕ}
    (hd_lo : 8 * N ≤ d ^ 2) (hd_hi : 4 * d ≤ N)
    (u v : Fin N) (huv : u ≠ v) (hu : d ≤ u.val) (hv : d ≤ v.val) :
    let Fcol := Finset.univ.filter (fun f : Fin N → Fin N => f u = f v)
    ((Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin w → Fin N) × (Fin K₂ → Fin N) =>
      p.1 u = p.1 v ∧ sfpDetects (d := d) (L := L) p.1 p.2.1 p.2.2 u v)).card : ℝ) /
      ((Fcol.card : ℝ) * (N : ℝ) ^ (w + K₂)) ≤
      2 * (w : ℝ) * ((w : ℝ) + 2 * (K₂ : ℝ)) / (d : ℝ) ^ 2 := by
  intro Fcol
  have hN2 : 2 ≤ N := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩ |>.trans_eq (Fintype.card_fin N)
  have hd1 : 1 ≤ d := by nlinarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  -- Helper: count of `(x₁, x₂)` where two distinct coordinates fall in `step1Anc u v` and `step1Anc v u`.
  have hpair_same : ∀ (f : Fin N → Fin N) (i j : Fin w), i ≠ j →
      (Finset.univ.filter (fun p : (Fin w → Fin N) × (Fin K₂ → Fin N) =>
        trailsCollideAt d L f (p.1 i) (p.1 j) u v)).card ≤
        (step1Anc d f u v).card * (step1Anc d f v u).card * N ^ (w + K₂ - 2) := by
    intro f i j hij
    have hw2 : 2 ≤ w := Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩ |>.trans_eq (Fintype.card_fin w)
    have hsub : Finset.univ.filter (fun p : (Fin w → Fin N) × (Fin K₂ → Fin N) =>
          trailsCollideAt d L f (p.1 i) (p.1 j) u v) ⊆
        Finset.univ.filter (fun p : (Fin w → Fin N) × (Fin K₂ → Fin N) =>
          p.1 i ∈ step1Anc d f u v ∧ p.1 j ∈ step1Anc d f v u) := by
      intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        trailsCollideAt_mem_step1Anc (Finset.mem_filter.mp hp).2 hu hv⟩
    refine le_trans (Finset.card_le_card hsub) ?_
    let e : {p : (Fin w → Fin N) × (Fin K₂ → Fin N) //
        p.1 i ∈ step1Anc d f u v ∧ p.1 j ∈ step1Anc d f v u} ≃
        (↥(step1Anc d f u v) × ↥(step1Anc d f v u)) ×
        (({k : Fin w // k ≠ i ∧ k ≠ j} → Fin N) × (Fin K₂ → Fin N)) :=
      { toFun := fun ⟨⟨x₁, x₂⟩, h1, h2⟩ =>
          ((⟨x₁ i, h1⟩, ⟨x₁ j, h2⟩), (fun k => x₁ k.1, x₂))
        invFun := fun ⟨⟨a, b⟩, r, x₂⟩ =>
          ⟨(fun k => if hk1 : k = i then a.1 else if hk2 : k = j then b.1 else r ⟨k, hk1, hk2⟩, x₂),
            by simp [hij.symm, a.2, b.2]⟩
        left_inv := fun ⟨⟨x₁, x₂⟩, _⟩ => by
          apply Subtype.ext; apply Prod.ext
          · funext k
            by_cases hk1 : k = i
            · subst hk1; simp
            · by_cases hk2 : k = j
              · subst hk2; simp [hk1]
              · simp [hk1, hk2]
          · rfl
        right_inv := fun ⟨⟨a, b⟩, r, x₂⟩ => by
          apply Prod.ext
          · apply Prod.ext
            · apply Subtype.ext; simp
            · apply Subtype.ext; simp [hij.symm]
          · apply Prod.ext
            · funext ⟨k, hk1, hk2⟩; simp [hk1, hk2]
            · rfl }
    have hc := Fintype.card_congr e
    rw [Fintype.card_subtype] at hc
    rw [hc, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_coe, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hrest : Fintype.card {k : Fin w // k ≠ i ∧ k ≠ j} = w - 2 := by
      have hS : Finset.univ.filter (fun k : Fin w => k ≠ i ∧ k ≠ j) =
          (Finset.univ.erase i).erase j := by ext k; simp [and_comm]
      rw [Fintype.card_subtype, hS,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    rw [hrest, ← pow_add]
    have hexp : w - 2 + K₂ = w + K₂ - 2 := by omega
    rw [hexp]
  have hpair_cross : ∀ (f : Fin N → Fin N) (i : Fin w) (j : Fin K₂) (B₁ B₂ : Finset (Fin N)),
      (Finset.univ.filter (fun p : (Fin w → Fin N) × (Fin K₂ → Fin N) =>
        p.1 i ∈ B₁ ∧ p.2 j ∈ B₂)).card = B₁.card * B₂.card * N ^ (w + K₂ - 2) := by
    intro f i j B₁ B₂
    have hw1 : 1 ≤ w := Nat.pos_of_ne_zero (Fin.pos i |>.ne')
    have hK1 : 1 ≤ K₂ := Nat.pos_of_ne_zero (Fin.pos j |>.ne')
    let e : {p : (Fin w → Fin N) × (Fin K₂ → Fin N) // p.1 i ∈ B₁ ∧ p.2 j ∈ B₂} ≃
        (↥B₁ × ↥B₂) × (({a : Fin w // a ≠ i} → Fin N) × ({b : Fin K₂ // b ≠ j} → Fin N)) :=
      { toFun := fun ⟨⟨x₁, x₂⟩, h1, h2⟩ => ((⟨x₁ i, h1⟩, ⟨x₂ j, h2⟩), (fun a => x₁ a.1, fun b => x₂ b.1))
        invFun := fun ⟨⟨a, b⟩, r₁, r₂⟩ =>
          ⟨(fun k => if hk : k = i then a.1 else r₁ ⟨k, hk⟩,
            fun k => if hk : k = j then b.1 else r₂ ⟨k, hk⟩), by simp [a.2, b.2]⟩
        left_inv := fun ⟨⟨x₁, x₂⟩, _⟩ => by
          apply Subtype.ext; apply Prod.ext
          · funext k; by_cases hk : k = i <;> simp [hk]
          · funext k; by_cases hk : k = j <;> simp [hk]
        right_inv := fun ⟨⟨a, b⟩, r₁, r₂⟩ => by
          apply Prod.ext
          · apply Prod.ext <;> (apply Subtype.ext; simp)
          · apply Prod.ext
            · funext ⟨k, hk⟩; simp [hk]
            · funext ⟨k, hk⟩; simp [hk] }
    have hc := Fintype.card_congr e
    rw [Fintype.card_subtype] at hc
    rw [hc, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_coe, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]
    have hc1 : Fintype.card {a : Fin w // a ≠ i} = w - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    have hc2 : Fintype.card {b : Fin K₂ // b ≠ j} = K₂ - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    rw [hc1, hc2, ← pow_add]
    have hexp : w - 1 + (K₂ - 1) = w + K₂ - 2 := by omega
    rw [hexp]
  -- For fixed `f`, union bound over all `w * (w - 1) + 2 * w * K₂` ordered pairs.
  have hper_f : ∀ f : Fin N → Fin N,
      (Finset.univ.filter (fun p : (Fin w → Fin N) × (Fin K₂ → Fin N) =>
        sfpDetects (d := d) (L := L) f p.1 p.2 u v)).card ≤
        (w * (w - 1) + 2 * w * K₂) * ((step1Anc d f u v).card * (step1Anc d f v u).card * N ^ (w + K₂ - 2)) := by
    intro f
    let S_same := (Finset.univ.filter (fun ij : Fin w × Fin w => ij.1 ≠ ij.2)).biUnion (fun ij =>
      Finset.univ.filter (fun p : (Fin w → Fin N) × (Fin K₂ → Fin N) =>
        trailsCollideAt d L f (p.1 ij.1) (p.1 ij.2) u v))
    let S_c1 := (Finset.univ : Finset (Fin w × Fin K₂)).biUnion (fun ij =>
      Finset.univ.filter (fun p : (Fin w → Fin N) × (Fin K₂ → Fin N) =>
        trailsCollideAt d L f (p.1 ij.1) (p.2 ij.2) u v))
    let S_c2 := (Finset.univ : Finset (Fin w × Fin K₂)).biUnion (fun ij =>
      Finset.univ.filter (fun p : (Fin w → Fin N) × (Fin K₂ → Fin N) =>
        trailsCollideAt d L f (p.2 ij.2) (p.1 ij.1) u v))
    have hcov : Finset.univ.filter (fun p : (Fin w → Fin N) × (Fin K₂ → Fin N) =>
          sfpDetects (d := d) (L := L) f p.1 p.2 u v) ⊆ S_same ∪ (S_c1 ∪ S_c2) := by
      intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨i, j, hij, hcol⟩ | ⟨i, j, hcol | hcol⟩
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(i, j),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(i, j),
          Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol⟩⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(i, j),
          Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol⟩⟩))
    have hcard_same_idx : (Finset.univ.filter (fun ij : Fin w × Fin w => ij.1 ≠ ij.2)).card =
        w * (w - 1) := by
      have hprod : (Finset.univ : Finset (Fin w × Fin w)) = Finset.univ ×ˢ Finset.univ :=
        Finset.univ_product_univ.symm
      rw [Finset.card_filter, hprod, Finset.sum_product]
      have hrow : ∀ i : Fin w, ∑ j : Fin w, (if i ≠ j then 1 else 0) = w - 1 := by
        intro i
        rw [← Finset.card_filter]
        have hfilt : Finset.univ.filter (fun j : Fin w => i ≠ j) = Finset.univ.erase i := by
          ext j; simp [ne_comm]
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hS1 : S_same.card ≤
        w * (w - 1) * ((step1Anc d f u v).card * (step1Anc d f v u).card * N ^ (w + K₂ - 2)) := by
      calc S_same.card
          ≤ ∑ ij ∈ Finset.univ.filter (fun ij : Fin w × Fin w => ij.1 ≠ ij.2),
              (Finset.univ.filter (fun p : (Fin w → Fin N) × (Fin K₂ → Fin N) =>
                trailsCollideAt d L f (p.1 ij.1) (p.1 ij.2) u v)).card := Finset.card_biUnion_le
        _ ≤ ∑ _ij ∈ Finset.univ.filter (fun ij : Fin w × Fin w => ij.1 ≠ ij.2),
              ((step1Anc d f u v).card * (step1Anc d f v u).card * N ^ (w + K₂ - 2)) :=
            Finset.sum_le_sum (fun ij hij => hpair_same f ij.1 ij.2 (Finset.mem_filter.mp hij).2)
        _ = _ := by rw [Finset.sum_const, hcard_same_idx, smul_eq_mul]
    have hS2 : S_c1.card ≤
        w * K₂ * ((step1Anc d f u v).card * (step1Anc d f v u).card * N ^ (w + K₂ - 2)) := by
      calc S_c1.card
          ≤ ∑ ij : Fin w × Fin K₂,
              (Finset.univ.filter (fun p : (Fin w → Fin N) × (Fin K₂ → Fin N) =>
                trailsCollideAt d L f (p.1 ij.1) (p.2 ij.2) u v)).card := Finset.card_biUnion_le
        _ ≤ ∑ ij : Fin w × Fin K₂,
              (Finset.univ.filter (fun p : (Fin w → Fin N) × (Fin K₂ → Fin N) =>
                p.1 ij.1 ∈ step1Anc d f u v ∧ p.2 ij.2 ∈ step1Anc d f v u)).card :=
            Finset.sum_le_sum (fun ij _ => Finset.card_le_card (fun p hp =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                trailsCollideAt_mem_step1Anc (Finset.mem_filter.mp hp).2 hu hv⟩))
        _ = ∑ _ij : Fin w × Fin K₂,
              ((step1Anc d f u v).card * (step1Anc d f v u).card * N ^ (w + K₂ - 2)) :=
            Finset.sum_congr rfl (fun ij _ => hpair_cross f ij.1 ij.2 _ _)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_fin, smul_eq_mul]
    have hS3 : S_c2.card ≤
        w * K₂ * ((step1Anc d f u v).card * (step1Anc d f v u).card * N ^ (w + K₂ - 2)) := by
      calc S_c2.card
          ≤ ∑ ij : Fin w × Fin K₂,
              (Finset.univ.filter (fun p : (Fin w → Fin N) × (Fin K₂ → Fin N) =>
                trailsCollideAt d L f (p.2 ij.2) (p.1 ij.1) u v)).card := Finset.card_biUnion_le
        _ ≤ ∑ ij : Fin w × Fin K₂,
              (Finset.univ.filter (fun p : (Fin w → Fin N) × (Fin K₂ → Fin N) =>
                p.1 ij.1 ∈ step1Anc d f v u ∧ p.2 ij.2 ∈ step1Anc d f u v)).card :=
            Finset.sum_le_sum (fun ij _ => Finset.card_le_card (fun p hp =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (trailsCollideAt_mem_step1Anc (Finset.mem_filter.mp hp).2 hu hv).2,
                (trailsCollideAt_mem_step1Anc (Finset.mem_filter.mp hp).2 hu hv).1⟩))
        _ = ∑ _ij : Fin w × Fin K₂,
              ((step1Anc d f v u).card * (step1Anc d f u v).card * N ^ (w + K₂ - 2)) :=
            Finset.sum_congr rfl (fun ij _ => hpair_cross f ij.1 ij.2 _ _)
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_fin, smul_eq_mul, mul_comm (step1Anc d f v u).card]
    calc (Finset.univ.filter (fun p : (Fin w → Fin N) × (Fin K₂ → Fin N) =>
            sfpDetects (d := d) (L := L) f p.1 p.2 u v)).card
        ≤ (S_same ∪ (S_c1 ∪ S_c2)).card := Finset.card_le_card hcov
      _ ≤ S_same.card + (S_c1.card + S_c2.card) :=
          le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      _ ≤ _ := by linarith
  -- Sum over `f ∈ Fcol`.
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
    · rw [Finset.card_filter]; simp [hf]
    · simp [hf]
  by_cases hwK2 : w + K₂ < 2
  · -- If `w + K₂ < 2`, then either `w = 0` or (`w = 1` and `K₂ = 0`), so `sfpDetects` is impossible!
    have hzero : (Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin w → Fin N) × (Fin K₂ → Fin N) =>
        p.1 u = p.1 v ∧ sfpDetects (d := d) (L := L) p.1 p.2.1 p.2.2 u v)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rcases (Finset.mem_filter.mp hp).2.2 with ⟨i, j, hij, _⟩ | ⟨i, j, _⟩
      · have hi := i.isLt; have hj := j.isLt
        exact hij (Fin.ext (by omega))
      · have hi := i.isLt; have hj := j.isLt; omega
    rw [hzero, Nat.cast_zero, zero_div]
    positivity
  · have hwK2' : 2 ≤ w + K₂ := Nat.not_lt.mp hwK2
    have hsum_nat :
        (Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin w → Fin N) × (Fin K₂ → Fin N) =>
          p.1 u = p.1 v ∧ sfpDetects (d := d) (L := L) p.1 p.2.1 p.2.2 u v)).card ≤
        (w * (w - 1) + 2 * w * K₂) * N ^ (w + K₂ - 2) *
          ∑ f ∈ Fcol, (step1Anc d f u v).card * (step1Anc d f v u).card := by
      rw [hcard_total]
      calc ∑ f ∈ Fcol, _
          ≤ ∑ f ∈ Fcol, (w * (w - 1) + 2 * w * K₂) *
              ((step1Anc d f u v).card * (step1Anc d f v u).card * N ^ (w + K₂ - 2)) :=
            Finset.sum_le_sum (fun f _ => hper_f f)
        _ = (w * (w - 1) + 2 * w * K₂) * N ^ (w + K₂ - 2) *
              ∑ f ∈ Fcol, (step1Anc d f u v).card * (step1Anc d f v u).card := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun f _ => by ring)
    set S_f : ℝ := ∑ f ∈ Fcol, ((step1Anc d f u v).card : ℝ) * ((step1Anc d f v u).card : ℝ)
    set M_cnt : ℝ := ((w * (w - 1) + 2 * w * K₂ : ℕ) : ℝ)
    set F_card : ℝ := (Fcol.card : ℝ)
    have hsum_real :
        ((Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin w → Fin N) × (Fin K₂ → Fin N) =>
          p.1 u = p.1 v ∧ sfpDetects (d := d) (L := L) p.1 p.2.1 p.2.2 u v)).card : ℝ) ≤
        M_cnt * (N : ℝ) ^ (w + K₂ - 2) * S_f := by
      dsimp only [M_cnt, S_f]
      exact_mod_cast hsum_nat
    have hFpos : (0 : ℝ) < F_card := by
      dsimp only [F_card]; rw [card_Fcol_eq huv]; positivity
    have hpow : (N : ℝ) ^ (w + K₂) = (N : ℝ) ^ (w + K₂ - 2) * (N : ℝ) ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have hstep_exp : S_f / F_card ≤ 2 * ((N : ℝ) / (d : ℝ)) ^ 2 :=
      expect_step1Anc_prod_Fcol_le hd1 hd_hi huv hu hv
    have hcount_le : M_cnt ≤ (w : ℝ) * ((w : ℝ) + 2 * (K₂ : ℝ)) := by
      have hnat : w * (w - 1) + 2 * w * K₂ ≤ w * (w + 2 * K₂) := by
        have h1 : w * (w - 1) ≤ w * w := Nat.mul_le_mul_left w (Nat.sub_le w 1)
        linarith
      have hreal : ((w * (w - 1) + 2 * w * K₂ : ℕ) : ℝ) ≤ ((w * (w + 2 * K₂) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hrhs : ((w * (w + 2 * K₂) : ℕ) : ℝ) = (w : ℝ) * ((w : ℝ) + 2 * (K₂ : ℝ)) := by
        push_cast; ring
      linarith
    have hSf_nn : 0 ≤ S_f := Finset.sum_nonneg (fun _ _ => by positivity)
    calc ((Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin w → Fin N) × (Fin K₂ → Fin N) =>
            p.1 u = p.1 v ∧ sfpDetects (d := d) (L := L) p.1 p.2.1 p.2.2 u v)).card : ℝ) /
            (F_card * (N : ℝ) ^ (w + K₂))
        ≤ (M_cnt * (N : ℝ) ^ (w + K₂ - 2) * S_f) /
            (F_card * ((N : ℝ) ^ (w + K₂ - 2) * (N : ℝ) ^ 2)) := by
          rw [← hpow]
          exact div_le_div_of_nonneg_right hsum_real (by positivity)
      _ = (M_cnt / (N : ℝ) ^ 2) * (S_f / F_card) := by
          field_simp [hNpos.ne', hFpos.ne']
      _ ≤ ((w : ℝ) * ((w : ℝ) + 2 * (K₂ : ℝ)) / (N : ℝ) ^ 2) * (2 * ((N : ℝ) / (d : ℝ)) ^ 2) :=
          mul_le_mul (div_le_div_of_nonneg_right hcount_le (by positivity)) hstep_exp
            (div_nonneg hSf_nn hFpos.le) (by positivity)
      _ = 2 * (w : ℝ) * ((w : ℝ) + 2 * (K₂ : ℝ)) / (d : ℝ) ^ 2 := by
          field_simp [hNpos.ne', hdpos.ne']

end
end VowParallelCollision
