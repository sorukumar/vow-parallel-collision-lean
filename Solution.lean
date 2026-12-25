/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import VowParallelCollision.Defs
public import VowParallelCollision.M1_CayleyForestAndSymmetry
public import VowParallelCollision.M2_SingleDPAndCubicRegime
public import VowParallelCollision.M3_GoldenSFPBoundsAndOptima
public import VowParallelCollision.M4_InverseGaussianAndLiteralVOW

/-!
# Complete Machine-Checked Proofs for `vow-parallel-collision-lean`

Publicly exposes all nine frozen theorems from `Challenge.lean` across Milestones M1–M4 with
complete kernel-checked proofs containing no placeholders or unverified reductions, relying strictly
on standard foundations (`propext`, `Classical.choice`, `Quot.sound`):

- **M1 (`VowParallelCollision.M1_CayleyForestAndSymmetry`):**
  1. `VowParallelCollision.cayley_forest_and_abel_identities`
  2. `VowParallelCollision.dp_ancestor_tree_exact_laws_and_symmetry`
- **M2 (`VowParallelCollision.M2_SingleDPAndCubicRegime`):**
  3. `VowParallelCollision.non_dp_cycle_trapping_exact_and_phase_transition`
  4. `VowParallelCollision.parallel_single_dp_hazard_and_cubic_regime`
- **M3 (`VowParallelCollision.M3_GoldenSFPBoundsAndOptima`):**
  5. `VowParallelCollision.finite_N_golden_sfp_rigorous_bounds`
  6. `VowParallelCollision.sfp_continuum_closed_form_and_algebraic_optima`
- **M4 (`VowParallelCollision.M4_InverseGaussianAndLiteralVOW`):**
  7. `VowParallelCollision.borel_inverse_gaussian_slot_traffic_and_chi2_tside`
  8. `VowParallelCollision.overwrite_vs_keepfirst_dominance_and_jensen_amplification`
  9. `VowParallelCollision.finite_N_vow_overwrite_and_poly_trail_equiv`
-/
