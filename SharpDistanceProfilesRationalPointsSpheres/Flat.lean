/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Profiles

/-!
# Euclidean transverse sections

Polar integration in dimension d turns a radial superlevel integral into
the volume of the corresponding set in a transverse hyperplane.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1
local notation "Plane" d:max => EuclideanSpace ℝ (Fin d)
open Metric
open scoped Pointwise

theorem flat_volume (hd : 1 ≤ d) (B : Set ℕ) (β : ℝ) (e : Prop) (s : ℝ) :
    volume.real {y : Plane d | s < profile B β e ‖y‖} =
      (d+1:ℝ) * volume.real (ball (0 : Space d) 1) * radialVolume d B β e s := by
  let _ : NeZero d := ⟨by omega⟩
  let U := {r : ℝ | s < profile B β e r}
  have hu : MeasurableSet U := measurableSet_lt measurable_const (profile_continuous B β e).measurable
  have hi : volume.real {y : Plane d | s < profile B β e ‖y‖} =
      ∫ y : Plane d, U.indicator (1 : ℝ → ℝ) ‖y‖ := by
    exact (integral_indicator_one (μ := volume) (hu.preimage (continuous_norm (E := Plane d)).measurable)).symm
  rw [hi,integral_fun_norm_addHaar volume (U.indicator (1 : ℝ → ℝ)),
    finrank_euclideanSpace_fin,← integral_Ici_eq_integral_Ioi]
  have he : (fun r : ℝ => r ^ (d-1) • U.indicator (1 : ℝ → ℝ) r) =
      U.indicator (fun r : ℝ => r ^ (d-1)) := by
    ext r
    by_cases hr : r ∈ U <;> simp [hr]
  rw [he,setIntegral_indicator hu,nsmul_eq_mul,smul_eq_mul]
  unfold radialVolume kappa
  rw [show Ici 0 ∩ U = {r : ℝ | 0 ≤ r ∧ s < profile B β e r} from rfl]
  have hv : 0 < volume.real (ball (0 : Space d) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  field_simp

end SharpDistanceProfilesRationalPointsSpheres
