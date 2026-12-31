/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Rescale

/-!
# Integrable power tails at an arbitrary positive scale

Layer cake and a linear substitution give both absolute integrability
and the integral at the two scales needed for the dilation argument.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

theorem dilation_integral {α p T b : ℝ} (hp : 0 < p) (hT : 0 < T) (hb : 0 < b)
    (hf : ∀ x : Sphere d, nearest A (α*T) T x < ∞)
    (hi : Integrable (fun x => (T * (nearest A (α*T) T x).toReal)^p) (sigma d)) :
    IntegrableOn (fun u : ℝ => tail A (α*T) T (b * u ^ p⁻¹)) (Ioi 0) ∧
    (∫ u in Ioi (0:ℝ), tail A (α*T) T (b * u ^ p⁻¹)) =
      (b ^ p)⁻¹ * moment A α p T := by
  let _ := sigma_probability d
  have hn : 0 ≤ᵐ[sigma d] (fun x => (T * (nearest A (α*T) T x).toReal)^p) :=
    Eventually.of_forall fun x => Real.rpow_nonneg (mul_nonneg hT.le ENNReal.toReal_nonneg) _
  let g := fun t : ℝ =>
    (sigma d).real {x | t < (T * (nearest A (α*T) T x).toReal)^p}
  have hg : IntegrableOn g (Ioi 0) := by
    have hm : Antitone g := fun _ _ h =>
      measureReal_mono (fun _ hx => lt_of_le_of_lt h hx) (measure_ne_top _ _)
    refine ⟨hm.measurable.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
      (show 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] g from
        Eventually.of_forall fun _ => measureReal_nonneg)).mpr ?_⟩
    have hfin := (hasFiniteIntegral_iff_ofReal hn).mp hi.hasFiniteIntegral
    rw [lintegral_eq_lintegral_meas_lt (sigma d) hn hi.aemeasurable] at hfin
    simpa only [g,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hfin
  have he : (fun u : ℝ => tail A (α*T) T (b * u ^ p⁻¹))
      =ᵐ[volume.restrict (Ioi (0:ℝ))] fun u => g (b ^ p * u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' := mem_Ioi.mp hu
    unfold g
    rw [scaled_power_tail hT.le hf hp (by positivity),
      Real.mul_rpow (by positivity) hu'.le,Real.rpow_rpow_inv hb.le hp.ne']
  constructor
  · have hgi : IntegrableOn (fun u => g (b^p*u)) (Ioi 0) := by
      rw [integrableOn_Ioi_comp_mul_left_iff g 0 (by positivity), mul_zero]
      exact hg
    exact Integrable.congr hgi he.symm
  · rw [integral_congr_ae he,integral_comp_mul_left_Ioi g 0 (by positivity),
      mul_zero,smul_eq_mul,moment,hi.integral_eq_integral_meas_lt hn]

end SharpDistanceProfilesRationalPointsSpheres
