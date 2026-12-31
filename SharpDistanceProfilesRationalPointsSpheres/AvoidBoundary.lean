/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.RayEvents
public import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Null events by translation

If translations eventually move each future ray out of a measurable test
set and the inverse images on the future cone have bounded height uniformly
near the limiting parameter, the corresponding hit event has zero mass
under any invariant probability.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Ix" d:max => Fin (d+2)
local notation "Mat" d:max => Matrix (Ix d) (Ix d) ℝ
local notation "ZMat" d:max => Matrix (Ix d) (Ix d) ℤ
local notation "last" d:max => Fin.last (d+1)
open Matrix
open scoped Topology
local notation "axis" d:max => Fin.castSucc (Fin.last d)

theorem translated_null (μ : Measure (Quotient (cosetRel d N))) [IsProbabilityMeasure μ]
    (hi : ∀ (a : motions d) (E : Set (Quotient (cosetRel d N))),
      MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E)
    {S : Set (Ix d → ℝ)} (hS : MeasurableSet S) (A : Set (Ix d → ZMod N))
    (a : ℝ → motions d) (B : ℝ)
    (hb : ∀ᶠ X in 𝓝[>] (1:ℝ), ∀ y, future d y →
      (a X).val *ᵥ y ∈ S → y (last d) ≤ B)
    (ha : ∀ y, future d y → ∀ᶠ X in 𝓝[>] (1:ℝ), (a X).val *ᵥ y ∉ S) :
    μ (rayEvent A S) = 0 := by
  have he (X : ℝ) := hi (a X) _ (ray_event_measurable A hS)
  have ht : Tendsto (fun X => μ (pullEvent (a X) (rayEvent A S))) (𝓝[>] (1:ℝ))
      (𝓝 (μ ∅)) := by
    apply tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure _ μ (fun X => (he X).1)
    intro q
    obtain ⟨g,rfl⟩ := Quotient.exists_rep q
    obtain ⟨s,hs⟩ := ray_list g B
    have h : ∀ᶠ X in 𝓝[>] (1:ℝ), ∀ w ∈ s, (a X).val *ᵥ rayImage g w ∉ S :=
      (eventually_all_finset s).mpr fun w _ => ha _ (ray_future g w)
    filter_upwards [h,hb] with X hX hB
    rw [pull_ray_event]
    refine iff_of_false ?_ (notMem_empty _)
    rintro ⟨w,_,hw⟩
    exact hX w (hs.self_of_nhds w (hB _ (ray_future g w) hw)) hw
  simp only [(fun X => (he X).2),measure_empty] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

/-- An isolated root test for the transverse boost. -/
theorem time_avoid {k z : ℝ} (hk : k ≠ 0 ∨ z ≠ 0) (c : ℝ) :
    ∀ᶠ X in 𝓝[>] (1:ℝ), (X^2*(k-z)+(k+z))/(2*X) ≠ c := by
  by_cases hc : k = c
  · subst c
    have he : ∀ᶠ X in 𝓝[>] (1:ℝ), X*(k-z) ≠ k+z := by
      by_cases hz : z = 0
      · filter_upwards [self_mem_nhdsWithin] with X (hX : 1 < X)
        subst z
        simp only [add_zero,sub_zero]
        exact fun h => hk.resolve_right (not_not.mpr rfl) (by
          apply mul_left_cancel₀ (sub_ne_zero.mpr hX.ne'); linarith)
      · have h : Continuous (fun X : ℝ => X*(k-z)) := by fun_prop
        exact (h.continuousWithinAt.eventually (eventually_ne_nhds (by
          change (1:ℝ)*(k-z) ≠ k+z; intro he; apply hz; linarith)))
    filter_upwards [self_mem_nhdsWithin,he] with X (hX : 1 < X) hn
    intro eq
    have hp : 0 < X := by linarith
    rw [div_eq_iff (by positivity)] at eq
    apply hn
    apply mul_left_cancel₀ (sub_ne_zero.mpr hX.ne')
    linarith
  · have h : ContinuousAt (fun X : ℝ => (X^2*(k-z)+(k+z))/(2*X)) 1 := by fun_prop (disch := norm_num)
    exact h.continuousWithinAt.eventually (eventually_ne_nhds (by
      change ((1:ℝ)^2*(k-z)+(k+z))/(2*1) ≠ c; intro he; apply hc; linarith))

end SharpDistanceProfilesRationalPointsSpheres
