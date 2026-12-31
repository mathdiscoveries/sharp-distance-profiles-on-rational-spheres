/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.FrozenTest

/-!
# Orbit decomposition of fixed profiles

A finite sum over the fibers of the orbit map transfers the
single-orbit height limit to the profiles with limiting flags.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology

theorem orbit_sum (hN : 1 ≤ N) (T : ℝ) (F : primitive d → ℝ) :
    (∑ v ∈ (finite_section (d := d) T).toFinset, F v) =
      ∑' i : ↥(range (orbit (d := d) N)),
        ∑ v ∈ ((finite_section T).toFinset.filter (· ∈ i.val)), F v := by
  let I := ↥(range (orbit (d := d) N))
  let _ : Fintype I := (finite_orbits d hN).fintype
  let g := fun v : primitive d => (⟨orbit N v,v,rfl⟩ : I)
  rw [← Finset.sum_fiberwise _ g,tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => by simp only [g,orbit_fiber]

theorem frozen_limit (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    (hc : ∀ i ∈ range (orbit (d := d) N), Tendsto (scaledCount i) atTop (𝓝 (density i)))
    {α t : ℝ} (hα : α ∈ Ico (0:ℝ) 1) (ht : 0 ≤ t) :
    ∃ c : ℝ, Tendsto (fun T => frozenSum A α T t) atTop (𝓝 c) := by
  let I := ↥(range (orbit (d := d) N))
  let _ : Fintype I := (finite_orbits d hN).fintype
  obtain ⟨R,_,hr⟩ := uniform_ray hd hN ha (finite_orbits d hN) hα
  have h (i : I) := frozen_test hd (hc i.val i.property)
    (hr i.property.choose α ⟨hα.1,le_rfl⟩) (allowed A i.property.choose ∧ α = 0) ht
  choose c h using h
  refine ⟨∑ i, c i,?_⟩
  simp_rw [frozenSum,orbit_sum hN,tsum_fintype]
  apply tendsto_finsetSum
  intro i _
  apply (h i).congr'
  refine Eventually.of_forall fun T => Finset.sum_congr rfl fun v hv => ?_
  have hi := (Finset.mem_filter.mp hv).2
  rw [← i.property.choose_spec] at hi
  obtain ⟨hx,hy⟩ := (orbit_spectra hd hN ha i.property.choose).2 v hi
  simp only [hx,hy]

theorem frozen_bounds (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {α T t : ℝ} (hα : α ∈ Ico (0:ℝ) 1) (hT : 0 < T) (ht : 0 ≤ t) :
    0 ≤ frozenSum A α T t ∧ frozenSum A α T t ≤ frozenSum A α T 0 := by
  obtain ⟨R,_,hr⟩ := uniform_ray hd hN ha (finite_orbits d hN) hα
  unfold frozenSum
  constructor
  · apply Finset.sum_nonneg
    intro v _
    have := ht_pos v
    exact mul_nonneg (by positivity) (radial_nonneg ..)
  refine Finset.sum_le_sum fun v _ => ?_
  rw [zero_mul]
  have := ht_pos v
  exact mul_le_mul_of_nonneg_left (volume_antitone d (hr v α ⟨hα.1,le_rfl⟩)
    id le_rfl (by positivity)) (by positivity)

end SharpDistanceProfilesRationalPointsSpheres
