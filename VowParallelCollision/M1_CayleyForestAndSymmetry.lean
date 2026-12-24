/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import VowParallelCollision.Defs
public import VowParallelCollision.M1.CayleyForest
public import VowParallelCollision.M1.DPAncestorTrees
public import VowParallelCollision.M1.Symmetry

/-!
# Milestone M1: Exact Cayley–Abel Forest Laws & Golden-Collision Symmetry

Proves Theorems 1 and 2 of `Challenge.lean` with verbatim signatures:
1. `cayley_forest_and_abel_identities`
2. `dp_ancestor_tree_exact_laws_and_symmetry`
-/

@[expose] public section

namespace VowParallelCollision

open scoped BigOperators Classical
noncomputable section

/-- **Theorem 1 (M1).** Classical rooted Cayley forest cardinality `k(k+m)^{m-1}` (via `abelTerm`),
its `k = 1` Cayley specialization `n^{n-2}` (kept explicitly to expose `ℕ`-truncation `1^(1-2) = 1`
at `n = 1`), and finite Abel sum identities. -/
theorem cayley_forest_and_abel_identities :
    (∀ m k : ℕ, (Finset.univ.filter (isRootedForest (m := m) (k := k))).card = abelTerm m k) ∧
    (∀ n : ℕ, 1 ≤ n → (Finset.univ.filter (isRootedForest (m := n - 1) (k := 1))).card = n ^ (n - 2)) ∧
    (∀ m x y : ℕ, ∑ j ∈ Finset.range (m + 1), m.choose j * abelTerm j x * abelTerm (m - j) y = abelTerm m (x + y)) ∧
    (∀ N d : ℕ, 1 ≤ d → d < N → let M := N - d
      ∑ k ∈ Finset.Icc 1 M, (M - 1).choose (k - 1) * k ^ (k - 2) * (N - k) ^ (M - k) = N ^ (M - 1)) ∧
    (∀ N d : ℕ, 1 ≤ d → d + 2 ≤ N → let M := N - d
      ∑ k₁ ∈ Finset.Icc 1 (M - 1), ∑ k₂ ∈ Finset.Icc 1 (M - k₁),
        (M - 2).choose (k₁ - 1) * (M - 1 - k₁).choose (k₂ - 1) * k₁ ^ (k₁ - 2) * k₂ ^ (k₂ - 2) * (N - k₁ - k₂) ^ (M - k₁ - k₂) =
        N ^ (M - 2)) :=
  ⟨card_isRootedForest_eq_abelTerm, card_isRootedForest_cayley, abel_binomial_identity,
    abel_single_tree_sum, abel_joint_pair_sum⟩

/-- **Theorem 2 (M1).** Exact single and golden-pair DP ancestor-tree laws (`y.val < d` is necessary
for `nonDPAnc`; `branchAnc` removes it) and finite-`N` Golden-Collision Symmetry Identity
(equivariance alone suffices; `(1/2) ∑_{u,v}` counts unordered pairs when `det` is symmetric). -/
theorem dp_ancestor_tree_exact_laws_and_symmetry :
    (∀ {N d : ℕ}, 1 ≤ d → d < N → ∀ (u : Fin N), d ≤ u.val → ∀ k : ℕ, 1 ≤ k → k ≤ N - d →
      unifProb (fun f : Fin N → Fin N => (nonDPAnc d f u).card = k) = singleTreeProb N d k) ∧
    (∀ {N d : ℕ}, 1 ≤ d → d + 2 ≤ N → ∀ (u v y : Fin N), u ≠ v → d ≤ u.val → d ≤ v.val → y.val < d →
      ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → 1 ≤ k₂ → k₁ + k₂ ≤ N - d →
        let Fyy := Finset.univ.filter (fun f : Fin N → Fin N => f u = y ∧ f v = y)
        ((Fyy.filter (fun f => (nonDPAnc d f u).card = k₁ ∧ (nonDPAnc d f v).card = k₂)).card : ℝ) / (Fyy.card : ℝ) =
          jointTreeProb N d k₁ k₂) ∧
    (∀ {N d : ℕ}, 1 ≤ d → d + 2 ≤ N → ∀ (u v : Fin N), u ≠ v → d ≤ u.val → d ≤ v.val →
      ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → 1 ≤ k₂ → k₁ + k₂ ≤ N - d →
        let Fcol := Finset.univ.filter (fun f : Fin N → Fin N => f u = f v)
        ((Fcol.filter (fun f => (branchAnc d f u v).card = k₁ ∧ (branchAnc d f v u).card = k₂)).card : ℝ) / (Fcol.card : ℝ) =
          jointTreeProb N d k₁ k₂) ∧
    (∀ {N : ℕ}, 2 ≤ N → ∀ (det : (Fin N → Fin N) → Fin N → Fin N → ℝ),
      (∀ f u v, det f u v ≠ 0 → u ≠ v ∧ f u = f v) →
      (∀ (σ : Equiv.Perm (Fin N)) f u v, det (fun x => σ (f (σ.symm x))) (σ u) (σ v) = det f u v) →
      ∀ (u₀ v₀ : Fin N), u₀ ≠ v₀ →
        let Fcol := Finset.univ.filter (fun f : Fin N → Fin N => f u₀ = f v₀)
        unifExpect (fun f : Fin N → Fin N => (1 / 2 : ℝ) * ∑ u : Fin N, ∑ v : Fin N, det f u v) =
          (((N : ℝ) - 1) / 2) * ((∑ f ∈ Fcol, det f u₀ v₀) / (Fcol.card : ℝ))) :=
  ⟨fun hd hdN u hu k hk1 hkM => unifProb_nonDPAnc_card hd hdN u hu k hk1 hkM,
    fun hd hdN u v y huv hu hv hy k₁ k₂ hk₁ hk₂ hk12 =>
      condProb_nonDPAnc_pair_Fyy hd hdN u v y huv hu hv hy k₁ k₂ hk₁ hk₂ hk12,
    fun hd hdN u v huv hu hv k₁ k₂ hk₁ hk₂ hk12 =>
      condProb_branchAnc_pair_Fcol hd hdN u v huv hu hv k₁ k₂ hk₁ hk₂ hk12,
    fun hN det hsupp hequiv u₀ v₀ h₀ =>
      golden_collision_symmetry_identity hN det hsupp hequiv u₀ v₀ h₀⟩

end
end VowParallelCollision
