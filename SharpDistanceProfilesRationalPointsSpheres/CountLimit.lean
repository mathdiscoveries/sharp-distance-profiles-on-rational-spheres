/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.SectionDifference
public import SharpDistanceProfilesRationalPointsSpheres.LayerCake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Normalized counts from a logarithmic expansion

Integrate the difference of weighted counts on relative height intervals.
The limiting integral of minus the logarithm is one, recovering the
coefficient without any error rate in the expansion.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology

theorem count_of_log (hd : 1 ≤ d) {i : Set (primitive d)} {c b : ℝ}
    (h : Tendsto (fun T => logSection i T - d*c*Real.log T) atTop (𝓝 b)) :
    Tendsto (scaledCount i) atTop (𝓝 c) := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨B,hB⟩ := section_difference hd h
  let F := fun T u : ℝ => logSection i T - logSection i (T * u ^ (d:ℝ)⁻¹)
  have hi : IntegrableOn (fun u => B + |c| * |Real.log u|) (Ioc (0:ℝ) 1) := by
    have h1 : IntegrableOn Real.log (Ioc 0 1) := intervalIntegral.intervalIntegrable_log'.1
    exact (integrableOn_const (by simp : volume (Ioc (0:ℝ) 1) ≠ ∞)).add
      (h1.abs.const_mul _)
  have he : (∫ u in Ioc (0:ℝ) 1, -c * Real.log u) = c := by
    rw [integral_const_mul,← intervalIntegral.integral_of_le zero_le_one,integral_log]
    simp
  refine Tendsto.congr' (f₁ := fun T => ∫ u in Ioc (0:ℝ) 1, F T u)
    ((eventually_gt_atTop 0).mono fun _ hT => count_integral hd i hT) ?_
  conv_rhs => rw [← he]
  refine tendsto_integral_filter_of_dominated_convergence (F := F) (f := fun u => -c * Real.log u)
    _ ?_ ?_ hi ?_
  · refine Eventually.of_forall fun T => Measurable.aestronglyMeasurable ?_
    exact measurable_const.sub ((logSection_mono i).measurable.comp
      (measurable_const.mul (measurable_id.pow_const _)))
  · filter_upwards [hB] with T hT
    exact ae_restrict_of_forall_mem measurableSet_Ioc (fun u hu => hT u hu)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hu' := hu.1
  have ht : Tendsto (fun T : ℝ => T * u ^ (d:ℝ)⁻¹) atTop atTop :=
    tendsto_id.atTop_mul_const (by positivity)
  have hx := (h.sub (h.comp ht)).add_const (-c * Real.log u)
  rw [sub_self,zero_add] at hx
  apply hx.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  simp only [F,Function.comp_apply,Real.log_mul hT.ne' (show u ^ (d:ℝ)⁻¹ ≠ 0 by positivity),
    Real.log_rpow hu.1]
  field_simp
  ring

theorem count_and_constant (hd : 1 ≤ d) {i : Set (primitive d)}
    (h : ∃ c b : ℝ, Tendsto (fun T => logSection i T - d*c*Real.log T) atTop (𝓝 b)) :
    Tendsto (scaledCount i) atTop (𝓝 (density i)) ∧
    ∃ b : ℝ, Tendsto (fun T => logSection i T - d*density i*Real.log T) atTop (𝓝 b) := by
  obtain ⟨c,b,hb⟩ := h
  have hc := count_of_log hd hb
  rw [density,hc.limUnder_eq]
  exact ⟨hc,b,hb⟩

end SharpDistanceProfilesRationalPointsSpheres
