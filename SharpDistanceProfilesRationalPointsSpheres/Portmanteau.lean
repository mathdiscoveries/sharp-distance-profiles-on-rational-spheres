/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.LightCone

/-!
# Open-set bounds and moving tests

A one-sided bound on each fixed open set suffices for convergence of
probabilities of moving events that stabilize locally almost everywhere.
The increasing interiors of eventual intersections give the approximation.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ] (ν : ℝ → Measure X)
  (hop : ∀ U : Set X, IsOpen U → ∀ r : ℝ, r < μ.real U →
    ∀ᶠ T in (atTop : Filter ℝ), r < (ν T).real U)
include hop in
theorem lower_open_bound (hf : ∀ᶠ T in atTop, IsProbabilityMeasure (ν T))
    {E : ℝ → Set X} {F : Set X}
    (he : ∀ᵐ x ∂μ, x ∈ F → ∀ᶠ p in 𝓝 x ×ˢ (atTop : Filter ℝ), p.1 ∈ E p.2)
    (r : ℝ) (hr : r < μ.real F) : ∀ᶠ T in atTop, r < (ν T).real (E T) := by
  let U := fun R : ℝ => interior {x | ∀ T ≥ R, x ∈ E T}
  have hm : Monotone U := fun _ _ h => interior_mono (fun _ hx T hT => hx T (h.trans hT))
  have hu : μ F ≤ μ (⋃ R, U R) := by
    apply measure_mono_ae
    filter_upwards [he] with x hx
    intro h
    obtain ⟨f,hf,k,hk,he'⟩ := eventually_prod_iff.mp (hx h)
    obtain ⟨R,hR⟩ := eventually_atTop.1 hk
    exact mem_iUnion.mpr ⟨R,mem_interior_iff_mem_nhds.mpr
      (mem_of_superset hf (fun y hy T hT => he' hy (hR T hT)))⟩
  have hh : r < μ.real (⋃ R, U R) := hr.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) hu)
  have ht : Tendsto (fun R => μ.real (U R)) atTop (𝓝 (μ.real (⋃ R, U R))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hm)
  obtain ⟨R,hR⟩ := (ht.eventually (lt_mem_nhds hh)).exists
  filter_upwards [hf,hop (U R) isOpen_interior r hR,eventually_ge_atTop R] with T hT h h'
  exact h.trans_le (measureReal_mono (fun _ hx => interior_subset hx T h') (measure_ne_top _ _))

include hop in
theorem moving_probability (hf : ∀ᶠ T in atTop, IsProbabilityMeasure (ν T))
    {E : ℝ → Set X} {F : Set X} (hm : ∀ T, MeasurableSet (E T)) (hn : MeasurableSet F)
    (he : ∀ᵐ x ∂μ, ∀ᶠ p in 𝓝 x ×ˢ (atTop : Filter ℝ), p.1 ∈ E p.2 ↔ x ∈ F) :
    Tendsto (fun T => (ν T).real (E T)) atTop (𝓝 (μ.real F)) := by
  apply tendsto_order.mpr
  constructor
  · exact lower_open_bound μ ν hop hf
      (he.mono fun _ h hx => h.mono fun _ hp => hp.mpr hx)
  intro r hr
  have h : 1-r < μ.real Fᶜ := by rw [probReal_compl_eq_one_sub hn]; linarith
  have hh := lower_open_bound μ ν hop hf (E := fun T => (E T)ᶜ)
    (he.mono fun _ h hx => h.mono fun _ hp => mt hp.mp hx) (1-r) h
  filter_upwards [hf,hh] with T ht hT
  rw [probReal_compl_eq_one_sub (hm T)] at hT
  linarith

end SharpDistanceProfilesRationalPointsSpheres
