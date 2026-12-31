/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Subcritical
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Rescaled strict tails

A power substitution turns the normalized spherical moment into an
integral on the same half-line as the profile expansion.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

theorem rescaled_moment {α p T : ℝ} (hp : 0 < p) (hT : 0 < T)
    (hf : ∀ x : Sphere d, nearest A (α*T) T x < ∞)
    (hi : Integrable (fun x => (T * (nearest A (α*T) T x).toReal)^p) (sigma d)) :
    (∫ u in Ioi (0:ℝ), Real.sqrt T ^ d * tail A (α*T) T (Real.sqrt T * u ^ p⁻¹)) =
      moment A α p T / T ^ ((p - d)/2) := by
  let _ := sigma_probability d
  have ht := Real.sqrt_pos.mpr hT
  have hn : 0 ≤ᵐ[sigma d] (fun x => (T * (nearest A (α*T) T x).toReal)^p) :=
    Eventually.of_forall fun x => Real.rpow_nonneg (mul_nonneg hT.le ENNReal.toReal_nonneg) _
  let g := fun t : ℝ =>
    (sigma d).real {x | t < (T * (nearest A (α*T) T x).toReal)^p}
  have he : (fun u : ℝ => tail A (α*T) T (Real.sqrt T * u ^ p⁻¹))
      =ᵐ[volume.restrict (Ioi (0:ℝ))] fun u => g (Real.sqrt T ^ p * u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' := mem_Ioi.mp hu
    unfold g
    rw [scaled_power_tail hT.le hf hp (by positivity),
      Real.mul_rpow (by positivity) hu'.le,Real.rpow_rpow_inv ht.le hp.ne']
  rw [integral_const_mul,integral_congr_ae he,integral_comp_mul_left_Ioi g 0 (by positivity),
    mul_zero,smul_eq_mul,moment,hi.integral_eq_integral_meas_lt hn]
  change _ * (_ * ∫ x in Ioi (0:ℝ), g x) = (∫ x in Ioi (0:ℝ), g x) / _
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hT.le,← Real.rpow_mul hT.le,
    show (p - d)/2 = 1/2*p - 1/2*d by ring,Real.rpow_sub hT]
  have hx := Real.rpow_pos_of_pos hT (1/2*d)
  have hy := Real.rpow_pos_of_pos hT (1/2*p)
  field_simp

end SharpDistanceProfilesRationalPointsSpheres
