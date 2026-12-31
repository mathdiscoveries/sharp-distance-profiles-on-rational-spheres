/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Sectors
public import SharpDistanceProfilesRationalPointsSpheres.TailBounds

/-!
# Comparison of a spherical event with a transverse volume

Normalize both axial cone volumes by the unit ball volume. In the height
scaling the same axial cutoff and the same shifts work at every center.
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

variable {B : Set ℕ} {β R a b H t : ℝ} {e : Prop}

theorem cap_compare (hd : 1 ≤ d) {z : Space d} (hz : ‖z‖ = 1)
    (hr : Ici R ⊆ radial B β) (ha : 0 < a) (hb : 0 < b) (hab : 1 ≤ a*b)
    (hR : R ≤ a) (ht : R^2 ≤ t) (hH0 : 0 ≤ H) (hH : H ≤ 1 - (R/a)^2) (e : Prop) :
    H^(d+1) * (a^d)⁻¹ * radialVolume d B β e ((t+R^2)*b) ≤
      (sigma d).real {x : Sphere d | t*b < profile B β e (a * dist x.val z)} ∧
    (sigma d).real {x : Sphere d | t*b < profile B β e (a * dist x.val z)} ≤
      (a^d)⁻¹ * radialVolume d B β e ((t-R^2)*b) := by
  obtain ⟨F,hF,hf,hn⟩ := axial_coordinates z hz
  let U := fun s H : ℝ => {p : ℝ × Plane d | p.1 ∈ Ioo (0:ℝ) H ∧
    s < profile B β e (a * ‖p.2‖ / p.1)}
  have hu (s H : ℝ) : volume (F ⁻¹' U s H) = volume (U s H) := by
    rw [← Measure.map_apply hF.measurable (show MeasurableSet (U s H) from
      slope_measurable B β e a s H),hF.map_eq]
  have hv (s H : ℝ) (hs : 0 ≤ s) (h : 0 ≤ H) :
      volume.real (F ⁻¹' U s H) =
        H^(d+1) * (a^d)⁻¹ * volume.real (ball (0 : Space d) 1) * radialVolume d B β e s := by
    rw [measureReal_def,hu]
    exact slope_volume hd hr ha hs e h
  let E := {x : Sphere d | t*b < profile B β e (a * dist x.val z)}
  have hm : MeasurableSet E := measurableSet_lt measurable_const
    ((profile_continuous _ _ _).comp
      (continuous_const.mul (continuous_subtype_val.dist continuous_const))).measurable
  have hp : 0 < volume.real (ball (0 : Space d) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have h0 := (sq_nonneg R).trans ht
  have hs := mul_nonneg (sub_nonneg.mpr ht) hb.le
  have hc : volume (F ⁻¹' U ((t-R^2)*b) 1) ≠ ∞ := by
    rw [hu]
    exact (slope_finite hr ha hs e 1).ne
  have hupp : Ioo (0:ℝ) 1 • (Subtype.val '' E) ⊆ F ⁻¹' U ((t-R^2)*b) 1 :=
    sector_upper hf hn hr ha hb hab hR ht
  have hlow : F ⁻¹' U ((t+R^2)*b) H ⊆ Ioo (0:ℝ) 1 • (Subtype.val '' E) :=
    sector_lower hf hn hr ha hb hab hR ht hH
  constructor
  · apply le_of_mul_le_mul_right _ hp
    rw [sector_probability E hm]
    apply le_trans _ (measureReal_mono hlow (measure_ne_top_of_subset hupp hc))
    rw [hv _ _ (by positivity) hH0]
    exact le_of_eq (by ring)
  · apply le_of_mul_le_mul_right _ hp
    rw [sector_probability E hm]
    apply (measureReal_mono hupp hc).trans
    rw [hv _ _ hs zero_le_one]
    exact le_of_eq (by ring)

theorem height_cap (hd : 1 ≤ d) (v : primitive d) {T : ℝ} (hT : 0 < T)
    (hr : Ici R ⊆ radial B β) (hT' : R^2 ≤ T) (ht : R^2 ≤ t) (e : Prop) :
    (1-R^2/T)^(d+1) * (height v*T)^(-(d:ℝ)/2) *
      radialVolume d B β e ((t+R^2)*Real.sqrt (height v/T)) ≤
      (sigma d).real {x : Sphere d | t * Real.sqrt (height v/T) <
        profile B β e (Real.sqrt (height v*T) * dist x.val (direction v))} ∧
    (sigma d).real {x : Sphere d | t * Real.sqrt (height v/T) <
        profile B β e (Real.sqrt (height v*T) * dist x.val (direction v))} ≤
      (height v*T)^(-(d:ℝ)/2) * radialVolume d B β e ((t-R^2)*Real.sqrt (height v/T)) := by
  have hv := ht_pos v
  have h1 := ht_one v
  have ha : T ≤ height v*T := le_mul_of_one_le_left hT.le h1
  have he : (height v*T)^(-(d:ℝ)/2) = ((Real.sqrt (height v*T))^d)⁻¹ := by
    rw [root_factor v hT,Real.sqrt_mul hv.le,mul_pow,mul_inv]
  rw [he]
  apply cap_compare hd (by simpa [mem_sphere] using direction_sphere v) hr
    (by positivity) (by positivity) _ _ ht
  · exact sub_nonneg.mpr ((div_le_one hT).mpr hT')
  · rw [div_pow, Real.sq_sqrt (by positivity)]
    exact sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg R) hT ha) _
  · rw [Real.sqrt_mul hv.le, Real.sqrt_div hv.le,
      show Real.sqrt (height v) * Real.sqrt T * (Real.sqrt (height v) / Real.sqrt T) =
        Real.sqrt (height v)^2 by have := Real.sqrt_pos.mpr hT; field_simp,Real.sq_sqrt hv.le]
    exact h1
  · exact le_trans (le_abs_self R) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hT'.trans ha))

end SharpDistanceProfilesRationalPointsSpheres
