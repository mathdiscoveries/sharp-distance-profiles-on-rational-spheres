/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Flat
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Volume of a cone cut off at a fixed axial height

A section at height u is a dilation by u/a of the transverse superlevel set.
Integrating over u yields the power of the truncation height.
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

variable {B : Set ℕ} {β R a s H : ℝ} {e : Prop}

theorem slope_measurable (B : Set ℕ) (β : ℝ) (e : Prop) (a s H : ℝ) :
    MeasurableSet {z : ℝ × Plane d | z.1 ∈ Ioo 0 H ∧
      s < profile B β e (a * ‖z.2‖ / z.1)} :=
  (measurableSet_Ioo.preimage measurable_fst).inter
    (measurableSet_lt measurable_const ((profile_continuous B β e).measurable.comp
      ((measurable_const.mul measurable_snd.norm).div measurable_fst)))

theorem slope_finite (hr : Ici R ⊆ radial B β) (ha : 0 < a) (hs : 0 ≤ s)
    (e : Prop) (H : ℝ) :
    volume {z : ℝ × Plane d | z.1 ∈ Ioo 0 H ∧
      s < profile B β e (a * ‖z.2‖ / z.1)} < ∞ := by
  refine lt_of_le_of_lt (measure_mono (show _ ⊆ Icc 0 H ×ˢ closedBall (0 : Plane d) (R*H/a)
      from ?_)) (IsCompact.measure_lt_top (isCompact_Icc.prod (isCompact_closedBall _ _)))
  rintro ⟨u,y⟩ ⟨⟨hu,hu'⟩,hx⟩
  change s < profile B β e (a * ‖y‖ / u) at hx
  have hy : a * ‖y‖ / u < R := lt_of_not_ge fun h => hx.not_ge ((profile_zero e (hr h)).le.trans hs)
  have hR : 0 ≤ R := (div_nonneg (mul_nonneg ha.le (norm_nonneg _)) hu.le).trans hy.le
  refine ⟨⟨hu.le,hu'.le⟩,?_⟩
  rw [mem_closedBall,dist_zero_right,le_div_iff₀ ha,mul_comm]
  exact ((div_lt_iff₀ hu).mp hy).le.trans (mul_le_mul_of_nonneg_left hu'.le hR)

theorem slice_measure (B : Set ℕ) (β : ℝ) (e : Prop) (s : ℝ) (ha : 0 < a)
    {u : ℝ} (hu : 0 < u) :
    volume.real {y : Plane d | s < profile B β e (a * ‖y‖ / u)} =
      (u/a)^d * volume.real {y : Plane d | s < profile B β e ‖y‖} := by
  have he : {y : Plane d | s < profile B β e (a * ‖y‖ / u)} =
      (u/a) • {y : Plane d | s < profile B β e ‖y‖} := by
    ext y
    constructor
    · intro hy
      refine ⟨(a/u) • y,?_,?_⟩
      · simp only [mem_ofPred_eq,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos ha hu)]
        rwa [div_mul_eq_mul_div]
      · change (u/a) • ((a/u) • y) = _
        rw [smul_smul,show u/a*(a/u) = 1 by field_simp,one_smul]
    · rintro ⟨z,hz,rfl⟩
      change s < profile B β e (a * ‖(u/a) • z‖ / u)
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hu ha),
        show a * (u/a * ‖z‖) / u = ‖z‖ by field_simp]
      exact hz
  rw [he,measureReal_def,Measure.addHaar_smul_of_nonneg volume (div_pos hu ha).le,
    finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem slope_volume (hd : 1 ≤ d) (hr : Ici R ⊆ radial B β) (ha : 0 < a) (hs : 0 ≤ s)
    (e : Prop) (hH : 0 ≤ H) :
    volume.real {z : ℝ × Plane d | z.1 ∈ Ioo 0 H ∧
      s < profile B β e (a * ‖z.2‖ / z.1)} =
      H^(d+1) * (a^d)⁻¹ * volume.real (ball (0 : Space d) 1) * radialVolume d B β e s := by
  let D := {z : ℝ × Plane d | z.1 ∈ Ioo 0 H ∧
      s < profile B β e (a * ‖z.2‖ / z.1)}
  have hm : MeasurableSet D := slope_measurable _ _ _ _ _ _
  have hf : volume D < ∞ := slope_finite hr ha hs e H
  have hi : Integrable (D.indicator (1 : ℝ × Plane d → ℝ)) volume :=
    (integrable_indicator_iff hm).mpr (integrableOn_const hf.ne)
  let U := {y : Plane d | s < profile B β e ‖y‖}
  have hu : (fun u : ℝ => ∫ y : Plane d, D.indicator (1 : ℝ × Plane d → ℝ) (u,y)) =
      (Ioo 0 H).indicator (fun u => (u/a)^d * volume.real U) := by
    funext u
    by_cases h : u ∈ Ioo 0 H
    · rw [indicator_of_mem h,← slice_measure B β e s ha h.1]
      have hme : MeasurableSet {y : Plane d | s < profile B β e (a * ‖y‖ / u)} :=
        measurableSet_lt measurable_const ((profile_continuous B β e).measurable.comp
          ((measurable_const.mul measurable_norm).div measurable_const))
      rw [← integral_indicator_one hme]
      apply integral_congr_ae
      filter_upwards with y
      simp [D,h.1,h.2,indicator]
    · rw [indicator_of_notMem h]
      have h0 : ¬ (0 < u ∧ u < H) := h
      simp [D,h0,indicator]
  change volume.real D = _
  rw [← integral_indicator_one hm,Measure.volume_eq_prod,integral_prod _ hi,hu,
    integral_indicator measurableSet_Ioo,integral_mul_const]
  simp_rw [div_pow]
  rw [integral_div,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hH,
    integral_pow,zero_pow (by omega : d+1 ≠ 0),sub_zero]
  unfold U
  rw [flat_volume hd B β e s]
  field_simp

end SharpDistanceProfilesRationalPointsSpheres
