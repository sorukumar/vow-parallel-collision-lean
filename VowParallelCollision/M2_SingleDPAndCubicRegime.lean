/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import VowParallelCollision.Defs
public import VowParallelCollision.M2.CycleTrappingExact
public import VowParallelCollision.M2.CycleTrappingPhase
public import VowParallelCollision.M2.ParallelDPBounds
public import VowParallelCollision.M2.HazardCubicRegime

/-!
# Milestone M2: Non-DP Cycle Trapping Phase Transition & Parallel Single-Collision Cubic Speedup

Proves Theorems 3 and 4 of `Challenge.lean` with verbatim signatures:
3. `non_dp_cycle_trapping_exact_and_phase_transition`
4. `parallel_single_dp_hazard_and_cubic_regime`
-/

@[expose] public section

namespace VowParallelCollision

open scoped BigOperators Classical
noncomputable section

/-- **Theorem 3 (M2).** Exact Step-1 non-DP cycle trapping `p_trap(N, d)`, explicit `N/d^2` ceiling
(asymptotic sharpness `ratio → 1⁻` is a numerical remark, not formalized; see `PAPER.md`),
quantitative Schulte-Geers lower bound, and continuum limit. -/
theorem non_dp_cycle_trapping_exact_and_phase_transition :
    (∀ N d : ℕ, 1 ≤ N → d ≤ N → unifProb (fun p : (Fin N → Fin N) × Fin N => isTrapped d p.1 p.2) = pTrapFormula N d) ∧
    (∀ N d : ℕ, 1 ≤ d → d ≤ N → pTrapFormula N d ≤ (N : ℝ) / (d : ℝ) ^ 2) ∧
    (∀ N d : ℕ, 1 ≤ N → d ≤ N → 1 - Real.sqrt (Real.pi / 2) * ((d : ℝ) / Real.sqrt (N : ℝ)) - 2 * (d : ℝ) / (N : ℝ) ≤ pTrapFormula N d) ∧
    (∀ (c : ℝ) (d : ℕ → ℕ), 0 < c → (∀ᶠ N in Filter.atTop, d N ≤ N) →
      Filter.Tendsto (fun N : ℕ => (d N : ℝ) / Real.sqrt (N : ℝ)) Filter.atTop (nhds c) →
      Filter.Tendsto (fun N : ℕ => pTrapFormula N (d N)) Filter.atTop (nhds (∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-c * u - u ^ 2 / 2))) ∧
      (∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-c * u - u ^ 2 / 2)) = 1 - c * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-c * u - u ^ 2 / 2)) :=
  ⟨unifProb_isTrapped_eq_pTrapFormula,
    pTrapFormula_le_div_sq,
    one_sub_schulte_geers_le_pTrapFormula,
    fun c d hc hd_le hd_lim =>
      ⟨pTrapFormula_tendsto_continuum c d hc hd_le hd_lim, integral_u_mul_exp_eq hc⟩⟩

/-- **Theorem 4 (M2).** Non-asymptotic trail bounds, small-probability parallel DP collision union
bound (non-vacuous for `m^2 d t^3 ≪ N^2`), and exact two-regime / cubic-speedup limits of the
defined continuous parallel hazard model (`hazardWallTime`, `dimlessWallTime`). -/
theorem parallel_single_dp_hazard_and_cubic_regime :
    (∀ N d L : ℕ, 1 ≤ d → d ≤ N → 1 ≤ L →
      pTrapFormula N d ≤ unifProb (fun p : (Fin N → Fin N) × Fin N => ¬ trailHitsDP d L p.1 p.2) ∧
      unifProb (fun p : (Fin N → Fin N) × Fin N => ¬ trailHitsDP d L p.1 p.2) ≤ pTrapFormula N d + (1 - (d : ℝ) / (N : ℝ)) ^ L ∧
      unifExpect (fun p : (Fin N → Fin N) × Fin N => (trailLen d p.1 L p.2 : ℝ)) ≤ ((N : ℝ) / (d : ℝ)) * (1 + (L : ℝ) / (d : ℝ))) ∧
    (∀ N d m t : ℕ, 1 ≤ d → d ≤ N → 1 ≤ t →
      unifProb (fun p : (Fin N → Fin N) × (Fin m → Fin N) =>
        ∃ i j : Fin m, i ≠ j ∧ ∃ u v : Fin N, trailsCollideAt d t p.1 (p.2 i) (p.2 j) u v) ≤
        ((m.choose 2 : ℕ) : ℝ) * (1 / (N : ℝ)) * ∑ s₁ ∈ Finset.range t, ∑ s₂ ∈ Finset.range t, (1 - (1 - (d : ℝ) / (N : ℝ)) ^ (t - max s₁ s₂)) ∧
      ((m.choose 2 : ℕ) : ℝ) * (1 / (N : ℝ)) * ∑ s₁ ∈ Finset.range t, ∑ s₂ ∈ Finset.range t, (1 - (1 - (d : ℝ) / (N : ℝ)) ^ (t - max s₁ s₂)) ≤
        ((m.choose 2 : ℕ) : ℝ) * ((d : ℝ) / (N : ℝ) ^ 2) * ((t : ℝ) * ((t : ℝ) + 1) * (2 * (t : ℝ) + 1) / 6)) ∧
    (∀ m N θ : ℝ, 0 < m → 0 < N → 0 < θ →
      (∀ t : ℝ, 0 ≤ t → (∫ s in (0 : ℝ)..t, (m ^ 2 * s / N) * (1 - Real.exp (-θ * (t - s)))) = hazardLambda m N θ t) ∧
      hazardWallTime m N θ = (1 / θ) * dimlessWallTime (m / (θ * Real.sqrt N))) ∧
    Filter.Tendsto (fun ρ : ℝ => dimlessWallTime ρ - Real.sqrt (Real.pi / 2) / ρ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
    Filter.Tendsto (fun ρ : ℝ => (ρ ^ 2 / 6) ^ ((1 : ℝ) / 3) * dimlessWallTime ρ) Filter.atTop (nhds (Real.Gamma (4 / 3))) ∧
    (∀ ρ : ℝ, 4 ≤ ρ → dimlessWallTime ρ < 1) :=
  ⟨trail_failure_sandwich_and_expect_le,
    parallel_dp_collision_union_bound,
    fun _ _ _ hm hN hθ =>
      ⟨fun _ ht => hazardLambda_integral_eq hm hN hθ ht, hazardWallTime_eq_dimless hm hN hθ⟩,
    dimlessWallTime_classical_limit,
    dimlessWallTime_cubic_limit,
    dimlessWallTime_lt_one_of_four_le⟩

end
end VowParallelCollision
