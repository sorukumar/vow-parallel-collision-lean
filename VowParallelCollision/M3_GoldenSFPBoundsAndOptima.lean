/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import VowParallelCollision.Defs
public import VowParallelCollision.M3.AlgebraicOptima
public import VowParallelCollision.M3.CondTrailWork
public import VowParallelCollision.M3.GoldenSFPLowerBound
public import VowParallelCollision.M3.JointTreeStirling
public import VowParallelCollision.M3.SFPContinuumLimit
import Mathlib.Tactic.Linarith

/-!
# Milestone M3: Rigorous Finite-`N` Golden-Collision `SFP` Bounds & Exact Continuum Closed Form

Proves Theorems 5 and 6 of `Challenge.lean` with verbatim signatures:
5. `finite_N_golden_sfp_rigorous_bounds`
6. `sfp_continuum_closed_form_and_algebraic_optima`
-/

@[expose] public section

namespace VowParallelCollision

open scoped BigOperators Classical
noncomputable section

/-- **Theorem 5 (M3).** First rigorous finite-`N` bounds for symmetric Static Fill-`w`-then-Probe
(`SFP`), conditioned on `f u = f v`: two-sided `pGold` bounds (upper bound informative for `w ≪ N`,
specifically `2w(w+2K₂) < d^2`, i.e. `w < N/18` in the corollary regime) and `O(N^{3/2}/√w)` work/collision. -/
theorem finite_N_golden_sfp_rigorous_bounds {N d L w K₂ : ℕ}
    (hw : 1 ≤ w) (hK₂ : 1 ≤ K₂) (hd_lo : 8 * N ≤ d ^ 2) (hd_hi : 4 * d ≤ N) (hL : 6 * N ≤ d * L)
    (u v : Fin N) (huv : u ≠ v) (hu : d ≤ u.val) (hv : d ≤ v.val) :
    let Fcol := Finset.univ.filter (fun f : Fin N → Fin N => f u = f v)
    let pGold : ℝ :=
      ((Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin w → Fin N) × (Fin K₂ → Fin N) =>
        p.1 u = p.1 v ∧ sfpDetects (d := d) (L := L) p.1 p.2.1 p.2.2 u v)).card : ℝ) / ((Fcol.card : ℝ) * (N : ℝ) ^ (w + K₂))
    let r₁ : ℝ := (w : ℝ) * (N : ℝ) / (8 * (d : ℝ) ^ 2); let r₂ : ℝ := (K₂ : ℝ) * (N : ℝ) / (8 * (d : ℝ) ^ 2)
    let expWork : ℝ :=
      (∑ p ∈ Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin w → Fin N) × (Fin K₂ → Fin N) => p.1 u = p.1 v),
        sfpCollectWork (d := d) (L := L) p.1 p.2.1 p.2.2) / ((Fcol.card : ℝ) * (N : ℝ) ^ (w + K₂))
    (1 / 2048 : ℝ) * ((d : ℝ) / (N : ℝ)) ^ 2 * (r₁ / (1 + r₁)) * (r₂ / (1 + r₂)) ≤ pGold ∧
    pGold ≤ 2 * (w : ℝ) * ((w : ℝ) + 2 * (K₂ : ℝ)) / (d : ℝ) ^ 2 ∧
    expWork ≤ ((w : ℝ) + (K₂ : ℝ)) * ((N : ℝ) / (d : ℝ)) * (1 + 2 * (L : ℝ) / (d : ℝ)) ∧
    (w * N ≤ d ^ 2 → d ^ 2 ≤ 16 * w * N → w ≤ K₂ → K₂ ≤ 4 * w → d * L ≤ 24 * N →
      expWork / pGold ≤ (10 ^ 7 : ℝ) * (N : ℝ) * Real.sqrt (N : ℝ) / Real.sqrt (w : ℝ)) := by
  intro Fcol pGold r₁ r₂ expWork
  have hN2 : 2 ≤ N := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩ |>.trans_eq (Fintype.card_fin N)
  have hL1 : 1 ≤ L := by nlinarith
  have hp_lo := sfp_pGold_lower_bound (L := L) (w := w) (K₂ := K₂) hw hK₂ hd_lo hd_hi hL u v huv hu hv
  have hp_hi := sfp_pGold_upper_bound (L := L) (w := w) (K₂ := K₂) hd_lo hd_hi u v huv hu hv
  have hexp := sfp_cond_expWork_le (L := L) (w := w) (K₂ := K₂) hd_lo hd_hi hL1 u v huv hu hv
  exact ⟨hp_lo, hp_hi, hexp,
    fun hd_wlo hd_whi hK_lo hK_hi hL_hi =>
      sfp_expWork_div_pGold_le hw hK₂ hd_lo hd_hi hL hN2 hp_lo hexp hd_wlo hd_whi hK_lo hK_hi hL_hi⟩

/-- **Theorem 6 (M3).** Algorithmic bridge (the common `N/(2w)` factor matches `sfpFiniteYield`'s
normalization) and continuum limit of the idealized (no-cutoff, non-DP-start, DP-image) `SFP`
census `sfpFiniteYield`, exact algebraic minimum `3√6/4` at `c₁ = √(2/3)`, and certified numeric
anchor `sfpAlphaCollect (107/100) (220/100) < 15665/10000`. -/
theorem sfp_continuum_closed_form_and_algebraic_optima :
    (∀ {N d L w K₂ : ℕ}, 1 ≤ d → d + 2 ≤ N → N - d ≤ L → 1 ≤ w →
      ∀ (u v y : Fin N), u ≠ v → d ≤ u.val → d ≤ v.val → y.val < d →
        let Fyy := Finset.univ.filter (fun f : Fin N → Fin N => f u = y ∧ f v = y)
        sfpFiniteYield N d w K₂ ≤ ((N : ℝ) / (2 * (w : ℝ))) *
          (((Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin w → Fin N) × (Fin K₂ → Fin N) =>
            p.1 u = y ∧ p.1 v = y ∧ sfpDetects (d := d) (L := L) p.1 p.2.1 p.2.2 u v)).card : ℝ) /
            ((Fyy.card : ℝ) * (N : ℝ) ^ (w + K₂)))) ∧
    (∀ (c₁ β : ℝ) (N d w K₂ : ℕ → ℕ), 0 < c₁ → 1 ≤ β →
      (∀ᶠ n in Filter.atTop, 1 ≤ w n ∧ 1 ≤ d n ∧ d n + 2 ≤ N n) →
      Filter.Tendsto (fun n => (w n : ℝ)) Filter.atTop Filter.atTop →
      Filter.Tendsto (fun n => (d n : ℝ) / (N n : ℝ)) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n => (d n : ℝ) / Real.sqrt ((w n : ℝ) * (N n : ℝ))) Filter.atTop (nhds c₁) →
      Filter.Tendsto (fun n => ((w n + K₂ n : ℕ) : ℝ) / (w n : ℝ)) Filter.atTop (nhds β) →
      Filter.Tendsto (fun n => sfpFiniteYield (N n) (d n) (w n) (K₂ n)) Filter.atTop (nhds (sfpDistYield c₁ β))) ∧
    (∀ c₁ : ℝ, 0 < c₁ → 3 * Real.sqrt 6 / 4 ≤ sfpAlphaCollect c₁ 1 ∧ (sfpAlphaCollect c₁ 1 = 3 * Real.sqrt 6 / 4 ↔ c₁ = Real.sqrt (2 / 3))) ∧
    sfpAlphaCollect (107 / 100) (220 / 100) < 15665 / 10000 :=
  ⟨fun hd1 hdN hL hw u v y huv hu hv hy =>
      sfpFiniteYield_le_scaled_pGoldDP hd1 hdN hL hw u v y huv hu hv hy,
    sfpFiniteYield_tendsto_sfpDistYield,
    sfpAlphaCollect_beta1_exact_min,
    sfpAlphaCollect_certified_bound⟩

end
end VowParallelCollision
