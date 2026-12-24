/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import VowParallelCollision.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-`N` Golden-Collision `S_N`-Symmetry Identity

Proves 2-transitivity of `Equiv.Perm (Fin N)` on distinct pairs and the exact finite-`N`
Golden-Collision Symmetry Identity (Theorem 2, conjunct 4).
-/

@[expose] public section

namespace VowParallelCollision

open scoped BigOperators Classical
noncomputable section

lemma exists_perm_pair {N : ℕ} {u₀ v₀ u v : Fin N} (h₀ : u₀ ≠ v₀) (h : u ≠ v) :
    ∃ σ : Equiv.Perm (Fin N), σ u₀ = u ∧ σ v₀ = v := by
  let σ₁ : Equiv.Perm (Fin N) := Equiv.swap u₀ u
  have h1 : σ₁ u₀ = u := Equiv.swap_apply_left u₀ u
  let v₁ : Fin N := σ₁ v₀
  have hv₁ : v₁ ≠ u := by
    intro heq
    have : σ₁ v₀ = σ₁ u₀ := heq.trans h1.symm
    exact h₀ (σ₁.injective this).symm
  let σ₂ : Equiv.Perm (Fin N) := Equiv.swap v₁ v
  refine ⟨σ₁.trans σ₂, ?_, ?_⟩
  · simp only [Equiv.trans_apply, h1]
    exact Equiv.swap_apply_of_ne_of_ne hv₁.symm h
  · simp only [Equiv.trans_apply]
    exact Equiv.swap_apply_left v₁ v

def conjPerm {N : ℕ} (σ : Equiv.Perm (Fin N)) : (Fin N → Fin N) ≃ (Fin N → Fin N) where
  toFun f x := σ (f (σ.symm x))
  invFun g x := σ.symm (g (σ x))
  left_inv f := by ext x; simp
  right_inv g := by ext x; simp

lemma sum_det_eq_of_equivariant {N : ℕ}
    (det : (Fin N → Fin N) → Fin N → Fin N → ℝ)
    (hequiv : ∀ (σ : Equiv.Perm (Fin N)) f u v,
      det (fun x => σ (f (σ.symm x))) (σ u) (σ v) = det f u v)
    {u₀ v₀ u v : Fin N} (h₀ : u₀ ≠ v₀) (h : u ≠ v) :
    ∑ f : Fin N → Fin N, det f u v = ∑ f : Fin N → Fin N, det f u₀ v₀ := by
  obtain ⟨σ, hu, hv⟩ := exists_perm_pair h₀ h
  rw [← Equiv.sum_comp (conjPerm σ)]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← hu, ← hv]
  exact hequiv σ f u₀ v₀

lemma golden_collision_symmetry_identity {N : ℕ} (hN : 2 ≤ N)
    (det : (Fin N → Fin N) → Fin N → Fin N → ℝ)
    (hsupp : ∀ f u v, det f u v ≠ 0 → u ≠ v ∧ f u = f v)
    (hequiv : ∀ (σ : Equiv.Perm (Fin N)) f u v,
      det (fun x => σ (f (σ.symm x))) (σ u) (σ v) = det f u v)
    (u₀ v₀ : Fin N) (h₀ : u₀ ≠ v₀) :
    let Fcol := Finset.univ.filter (fun f : Fin N → Fin N => f u₀ = f v₀)
    unifExpect (fun f : Fin N → Fin N => (1 / 2 : ℝ) * ∑ u : Fin N, ∑ v : Fin N, det f u v) =
      (((N : ℝ) - 1) / 2) * ((∑ f ∈ Fcol, det f u₀ v₀) / (Fcol.card : ℝ)) := by
  intro Fcol
  have hdiag : ∀ (f : Fin N → Fin N) (u : Fin N), det f u u = 0 := by
    intro f u
    by_contra hne
    exact (hsupp f u u hne).1 rfl
  have hsum_Fcol : ∑ f : Fin N → Fin N, det f u₀ v₀ = ∑ f ∈ Fcol, det f u₀ v₀ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro f _ hfnot
    by_contra hne
    have hcol : f u₀ = f v₀ := (hsupp f u₀ v₀ hne).2
    exact hfnot (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hcol⟩)
  have hswap :
      ∑ f : Fin N → Fin N, (1 / 2 : ℝ) * ∑ u : Fin N, ∑ v : Fin N, det f u v =
        (1 / 2 : ℝ) * ∑ u : Fin N, ∑ v : Fin N, ∑ f : Fin N → Fin N, det f u v := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
  have hinner : ∀ u : Fin N,
      ∑ v : Fin N, ∑ f : Fin N → Fin N, det f u v =
        ((N - 1 : ℕ) : ℝ) * ∑ f ∈ Fcol, det f u₀ v₀ := by
    intro u
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    have hzero : ∑ f : Fin N → Fin N, det f u u = 0 := by
      simp [hdiag]
    rw [hzero, zero_add]
    have hconst : ∀ v ∈ Finset.univ.erase u,
        ∑ f : Fin N → Fin N, det f u v = ∑ f ∈ Fcol, det f u₀ v₀ := by
      intro v hv
      have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
      rw [sum_det_eq_of_equivariant det hequiv h₀ huv, hsum_Fcol]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.erase u).card = N - 1 := by
      simp [Finset.card_erase_of_mem]
    rw [hcard]
  have htotal_sum :
      ∑ u : Fin N, ∑ v : Fin N, ∑ f : Fin N → Fin N, det f u v =
        (N : ℝ) * ((N : ℝ) - 1) * ∑ f ∈ Fcol, det f u₀ v₀ := by
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    rw [hsub]
  unfold unifExpect
  rw [hswap, htotal_sum]
  have hcard_fun : (Fintype.card (Fin N → Fin N) : ℝ) = (N : ℝ) ^ N := by
    simp
  have hcard_Fcol : (Fcol.card : ℝ) = (N : ℝ) ^ (N - 1) := by
    exact_mod_cast card_Fcol_eq h₀
  rw [hcard_fun, hcard_Fcol]
  have hpow : (N : ℝ) ^ N = (N : ℝ) * (N : ℝ) ^ (N - 1) := by
    rw [← pow_succ', show N - 1 + 1 = N by omega]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hpowne : (N : ℝ) ^ (N - 1) ≠ 0 := pow_ne_zero _ hNne
  rw [hpow]
  field_simp [hNne, hpowne]

end
end VowParallelCollision
