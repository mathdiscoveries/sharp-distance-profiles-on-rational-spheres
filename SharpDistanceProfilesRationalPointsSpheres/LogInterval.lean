/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.SquareMove
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Integration of bounded count functions over compact logarithmic intervals. -/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

open scoped Interval
open intervalIntegral
variable {F : ℝ → X → ℝ} (hm : Measurable (Function.uncurry F))
    (hb : ∀ l u : ℝ, ∃ B : ℝ, ∀ t ∈ Icc l u, ∀ x, ‖F t x‖ ≤ B)
include hm hb

theorem log_interval (x : X) (T S : ℝ) :
    IntervalIntegrable (fun t => F t x) volume T S := by
  obtain ⟨B,hB⟩ := hb (min T S) (max T S)
  have : IsFiniteMeasure (volume.restrict (Ι T S)) := isFiniteMeasure_restrict.mpr (by simp [uIoc])
  rw [intervalIntegrable_iff]
  exact (integrable_const B).mono'
    (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_uIoc).mono fun t ht => hB t ⟨ht.1.le,ht.2⟩ x)

theorem log_bounded (T S : ℝ) :
    Measurable (fun x => ∫ t in T..S, F t x) ∧
    ∃ B : ℝ, ∀ x, |∫ t in T..S, F t x| ≤ B := by
  obtain ⟨B,hB⟩ := hb (min T S) (max T S)
  constructor
  · unfold intervalIntegral
    exact (hm.stronglyMeasurable.integral_prod_left'.measurable).sub
      hm.stronglyMeasurable.integral_prod_left'.measurable
  refine ⟨B * |S-T|,fun x => ?_⟩
  rw [← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => hB t ⟨ht.1.le,ht.2⟩ x

omit hm hb in
theorem log_swap (ν : Measure Y) [IsProbabilityMeasure ν]
    {Z : ℝ → Y → ℝ} (hz : Measurable (Function.uncurry Z))
    (T S : ℝ) {B : ℝ} (h : ∀ t ∈ Ι T S, ∀ᵐ y ∂ν, ‖Z t y‖ ≤ B) :
    (∫ y, (∫ t in T..S, Z t y) ∂ν) = ∫ t in T..S, ∫ y, Z t y ∂ν := by
  have : IsFiniteMeasure (volume.restrict (Ι T S)) := isFiniteMeasure_restrict.mpr (by simp [uIoc])
  symm
  apply intervalIntegral_integral_swap
  apply (integrable_const B).mono' hz.aestronglyMeasurable
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hz.norm measurable_const)]
  exact (ae_restrict_mem measurableSet_uIoc).mono h

theorem log_mean (μ : Measure X) [IsProbabilityMeasure μ] (T S : ℝ) :
    (∫ x, (∫ t in T..S, F t x) ∂μ) = ∫ t in T..S, ∫ x, F t x ∂μ := by
  obtain ⟨B,hB⟩ := hb (min T S) (max T S)
  exact log_swap μ hm T S (B := B) fun t ht => ae_of_all _ (hB t ⟨ht.1.le,ht.2⟩)

omit hm hb in
theorem end_limit {f : ℝ → ℝ} {c : ℝ} (hc : Tendsto f atTop (𝓝 c))
    (hi : ∀ T S, IntervalIntegrable f volume T S) (s : ℝ) :
    Tendsto (fun T => ∫ t in T..T-s, f t) atTop (𝓝 (-s*c)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < ε/(|s|+1) := by positivity
  obtain ⟨R,hR⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hc _ hp)
  filter_upwards [eventually_ge_atTop (R+|s|)] with T hT
  rw [dist_eq_norm,show -s*c = ∫ _ : ℝ in T..T-s, c by
    rw [intervalIntegral.integral_const,smul_eq_mul]; ring,
    ← intervalIntegral.integral_sub (hi T _) intervalIntegrable_const]
  apply lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε/(|s|+1)) ?_)
  · rw [show T-s-T = -s by ring,abs_neg,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith
  intro t ht
  rw [← dist_eq_norm]
  exact (hR t (le_trans (le_min (by linarith [abs_nonneg s]) (by linarith [le_abs_self s]))
    ht.1.le)).le

end SharpDistanceProfilesRationalPointsSpheres
