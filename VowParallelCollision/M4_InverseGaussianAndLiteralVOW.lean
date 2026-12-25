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
public import VowParallelCollision.M4.BorelAndIGTraffic
public import VowParallelCollision.M4.OverwriteCTMC
public import VowParallelCollision.M4.LiteralVOWOverwrite
public import VowParallelCollision.M4.PolyTrailEquiv
import Mathlib.Tactic.Linarith

/-!
# Milestone M4: Inverse-Gaussian Slot Traffic, `OW > KF` Dominance & Literal vOW 1999 Finite-`N` Proof

Proves Theorems 7, 8, and 9 of `Challenge.lean` with verbatim signatures:
7. `borel_inverse_gaussian_slot_traffic_and_chi2_tside`
8. `overwrite_vs_keepfirst_dominance_and_jensen_amplification`
9. `finite_N_vow_overwrite_and_poly_trail_equiv`
-/

@[expose] public section

namespace VowParallelCollision

open scoped BigOperators Classical
noncomputable section

/-- **Theorem 7 (M4).** Exact Borel and step-1 basin moments/PGFs, universal scaling sandwich,
Inverse-Gaussian `IG(1, c₁²)` slot-traffic limit (both Borel and step-1 basin laws),
IG Laplace transform / mean / variance, and `χ₁²` limit of the T-side PGF. -/
theorem borel_inverse_gaussian_slot_traffic_and_chi2_tside :
    (∀ θ : ℝ, 0 < θ → θ < 1 →
      (∑' k : ℕ, borelPMF θ k) = 1 ∧ (∑' k : ℕ, (k : ℝ) * borelPMF θ k) = 1 / θ ∧ (∑' k : ℕ, (k : ℝ) ^ 2 * borelPMF θ k) = 1 / θ ^ 3 ∧
      (∀ z : ℝ, 0 ≤ z → z ≤ 1 → borelPGF θ z = z * Real.exp ((1 - θ) * (borelPGF θ z - 1))) ∧
      (∑' n : ℕ, step1BasinPMF θ n) = 1 ∧ (∑' n : ℕ, (n : ℝ) * step1BasinPMF θ n) = 1 / θ ∧
      (∑' n : ℕ, (n : ℝ) ^ 2 * step1BasinPMF θ n) = (1 + 2 * θ - θ ^ 2) / θ ^ 3 ∧
      (∀ z : ℝ, 0 < z → z ≤ 1 → step1BasinPGF θ z = borelPGF θ (z * Real.exp (θ * (z - 1))) / z) ∧
      (∀ s : ℝ, 0 ≤ s → θ * (Real.sqrt (1 + 2 * s) - 1) - s * θ ^ 2 ≤ 1 - borelPGF θ (Real.exp (-s * θ ^ 2)) ∧
        1 - borelPGF θ (Real.exp (-s * θ ^ 2)) ≤ θ * (Real.sqrt (1 + 2 * s) - 1))) ∧
    (∀ (c₁ : ℝ), 0 < c₁ →
      (∀ (θ : ℕ → ℝ) (M : ℕ → ℕ), (∀ᶠ n in Filter.atTop, 0 < θ n ∧ θ n < 1) → Filter.Tendsto θ Filter.atTop (nhds 0) →
        Filter.Tendsto (fun n => (M n : ℝ) * θ n) Filter.atTop (nhds (c₁ ^ 2)) → ∀ s : ℝ, 0 ≤ s →
          Filter.Tendsto (fun n => (borelPGF (θ n) (Real.exp (-s * θ n / (M n : ℝ)))) ^ (M n))
            Filter.atTop (nhds (Real.exp (-c₁ ^ 2 * (Real.sqrt (1 + 2 * s / c₁ ^ 2) - 1)))) ∧
          Filter.Tendsto (fun n => (step1BasinPGF (θ n) (Real.exp (-s * θ n / (M n : ℝ)))) ^ (M n))
            Filter.atTop (nhds (Real.exp (-c₁ ^ 2 * (Real.sqrt (1 + 2 * s / c₁ ^ 2) - 1))))) ∧
      (∀ s : ℝ, 0 ≤ s → (∫ x in Set.Ioi (0 : ℝ), igDensity c₁ x * Real.exp (-s * x)) = Real.exp (-c₁ ^ 2 * (Real.sqrt (1 + 2 * s / c₁ ^ 2) - 1))) ∧
      (∫ x in Set.Ioi (0 : ℝ), x * igDensity c₁ x) = 1 ∧ (∫ x in Set.Ioi (0 : ℝ), (x - 1) ^ 2 * igDensity c₁ x) = 1 / c₁ ^ 2) ∧
    (∀ s : ℝ, 0 ≤ s →
      Filter.Tendsto (fun θ : ℝ => tSidePGF θ (Real.exp (-s * θ ^ 2))) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / Real.sqrt (1 + 2 * s))) ∧
      (∫ x in Set.Ioi (0 : ℝ), (1 / Real.sqrt (2 * Real.pi * x)) * Real.exp (-x / 2) * Real.exp (-s * x)) = 1 / Real.sqrt (1 + 2 * s)) := by
  refine ⟨fun θ hθ0 hθ1 => ?_, fun c₁ hc₁ => ?_, fun s hs => tSidePGF_and_chi2_limit hs⟩
  · have hm := tsum_mul_borelPMF_eq hθ0 hθ1
    have hsb := step1Basin_moments hθ0 hθ1
    exact ⟨tsum_borelPMF_eq_one hθ0 hθ1, hm.1, hm.2,
      fun z hz0 hz1 => borelPGF_functional_eq hθ0 hθ1 hz0 hz1,
      hsb.1, hsb.2.1, hsb.2.2,
      fun z hz0 hz1 => step1BasinPGF_eq hθ0 hθ1 hz0 hz1,
      fun s hs => borel_scaling_sandwich hθ0 hθ1 hs⟩
  · have hig := igDensity_laplace_mean_var hc₁
    exact ⟨ig_slot_traffic_limits hc₁, hig.1, hig.2.1, hig.2.2⟩

/-- **Theorem 8 (M4).** Analysis of the 3-state CTMC model of a single hash slot: closed-form
`pHitKF`, exact `OW`/`KF` total-collision equivalence (`totOW = totKF = 2 la lb · totColKernel`),
strict `OW > KF` first-hit dominance, and strict Jensen amplification under `IG(1, c₁²)` traffic. -/
theorem overwrite_vs_keepfirst_dominance_and_jensen_amplification :
    (∀ β la lb lo : ℝ, 0 < β → 0 < la → 0 < lb → 0 < lo →
      let Λ := la + lb + lo
      let totOW := ∫ t in (0 : ℝ)..β, (lb * (NormedSpace.exp (t • owFullCTMC la lb lo)) 1 0 + la * (NormedSpace.exp (t • owFullCTMC la lb lo)) 2 0)
      let totKF := ∫ t in (0 : ℝ)..β, (lb * (la / Λ) * (1 - Real.exp (-Λ * t)) + la * (lb / Λ) * (1 - Real.exp (-Λ * t)))
      pHitKF β la lb lo =
        (la / Λ) * ((1 - Real.exp (-Λ * β)) - (Λ / (la + lo)) * (Real.exp (-lb * β) - Real.exp (-Λ * β))) +
        (lb / Λ) * ((1 - Real.exp (-Λ * β)) - (Λ / (lb + lo)) * (Real.exp (-la * β) - Real.exp (-Λ * β))) ∧
      totOW = totKF ∧ totKF = 2 * la * lb * totColKernel β Λ ∧
      pHitKF β la lb lo < pHitOW β la lb lo) ∧
    (∀ β u c₁ : ℝ, 0 < β → 0 ≤ u → 0 < c₁ →
      StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun r => totColKernel β (r + u)) ∧
      totColKernel β (1 + u) < ∫ r in Set.Ioi (0 : ℝ), totColKernel β (r + u) * igDensity c₁ r) := by
  refine ⟨fun β la lb lo hβ hla hlb hlo => ?_, fun β u c₁ hβ hu hc₁ => totColKernel_strictConvex_and_jensen hβ hu hc₁⟩
  have htot := totOW_eq_totKF_and_kernel hβ hla hlb hlo
  exact ⟨pHitKF_closed_form hβ hla hlb hlo, htot.1, htot.2, pHitKF_lt_pHitOW hβ hla hlb hlo⟩

/-- **Theorem 9 (M4).** (i) First rigorous finite-`N` `O(N^{3/2}/√w)` bound for symmetric literal
Direct-Mapped Always-Overwrite vOW 1999 (`pGoldOW`, `expWork` conditioned on `f u = f v`).
(ii) Transfer lemma: the `q`-trail law equivalence of `quotient-rho-mixing-lean`'s
`gf2_poly_twise_indep_and_qtrail_equiv`, transposed from `φ`-quantized orbit rho-steps to direct
iteration of a degree-`<t` polynomial self-map `polyMap` (`q * L ≤ t`). -/
theorem finite_N_vow_overwrite_and_poly_trail_equiv :
    (∀ {N d L w K : ℕ}, 1 ≤ w → 2 ≤ K → 8 * N ≤ d ^ 2 → 4 * d ≤ N → 6 * N ≤ d * L →
      ∀ (u v : Fin N), u ≠ v → d ≤ u.val → d ≤ v.val →
        let Fcol := Finset.univ.filter (fun f : Fin N → Fin N => f u = f v)
        let pGoldOW : ℝ :=
          ((Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin K → Fin N) =>
            p.1 u = p.1 v ∧ owDetects (d := d) (L := L) (w := w) p.1 p.2 u v)).card : ℝ) / ((Fcol.card : ℝ) * (N : ℝ) ^ K)
        let expWork : ℝ :=
          (∑ p ∈ Finset.univ.filter (fun p : (Fin N → Fin N) × (Fin K → Fin N) => p.1 u = p.1 v),
            owCollectWork (d := d) (L := L) p.1 p.2) / ((Fcol.card : ℝ) * (N : ℝ) ^ K)
        (1 / 8192 : ℝ) * ((d : ℝ) / (N : ℝ)) ^ 2 *
          ((K : ℝ) * ((K : ℝ) - 1) * ((N : ℝ) / (8 * (d : ℝ) ^ 2)) ^ 2 /
            (1 + (K : ℝ) * (2 / (w : ℝ) + 20 * (N : ℝ) / (d : ℝ) ^ 2)) ^ 2) ≤ pGoldOW ∧
        expWork ≤ (K : ℝ) * ((N : ℝ) / (d : ℝ)) * (1 + 2 * (L : ℝ) / (d : ℝ)) ∧
        (2 ≤ w → w ≤ K → K ≤ 12 * w → w * N ≤ d ^ 2 → d ^ 2 ≤ 16 * w * N → d * L ≤ 24 * N →
          expWork / pGoldOW ≤ (10 ^ 11 : ℝ) * (N : ℝ) * Real.sqrt (N : ℝ) / Real.sqrt (w : ℝ))) ∧
    (∀ {F : Type*} [Field F] [Fintype F] {q L t : ℕ}, q * L ≤ t → ∀ (τ : Fin q → Fin (L + 1) → F),
      unifProb (fun p : (Fin t → F) × (Fin q → F) => ∀ (i : Fin q) (s : Fin (L + 1)), (polyMap p.1)^[s.val] (p.2 i) = τ i s) =
      unifProb (fun p : (F → F) × (Fin q → F) => ∀ (i : Fin q) (s : Fin (L + 1)), p.1^[s.val] (p.2 i) = τ i s)) := by
  refine ⟨fun {N d L w K} hw hK hd_lo hd_hi hL u v huv hu hv => ?_, fun hqt τ => polyMap_qtrail_equiv hqt τ⟩
  intro Fcol pGoldOW expWork
  have hN2 : 2 ≤ N := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩ |>.trans_eq (Fintype.card_fin N)
  have hL1 : 1 ≤ L := by nlinarith
  have hpGold := ow_pGold_lower_bound (L := L) (w := w) (K := K) hw hK hd_lo hd_hi hL u v huv hu hv
  have hexpWork := ow_cond_expWork_le (L := L) (K := K) hd_lo hd_hi hL1 u v huv hu hv
  exact ⟨hpGold, hexpWork, fun hw2 hK_lo hK_hi hd_wlo hd_whi hL_hi =>
    ow_expWork_div_pGold_le hd_lo hd_hi hN2 hpGold hexpWork hw2 hK_lo hK_hi hd_wlo hd_whi hL_hi⟩

end
end VowParallelCollision
