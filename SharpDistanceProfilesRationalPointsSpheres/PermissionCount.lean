/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.TotalDensity

/-!
# Counts of a congruence set

Separate each finite section into orbits and evaluate the permission test
at the chosen representative before taking limits.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology

theorem permission_count (hN : 1 ≤ N)
    (hc : ∀ i ∈ range (orbit (d := d) N), Tendsto (scaledCount i) atTop (𝓝 (density i)))
    {F : primitive d → ℝ} (hF : ∀ v, F v = if allowed A v then 1 else 0) :
    Tendsto (scaledCount {v | allowed A v}) atTop
      (𝓝 (∑' i : ↥(range (orbit (d := d) N)), density i.val * F i.property.choose)) := by
  let : Fintype (↥(range (orbit (d := d) N))) := (finite_orbits d hN).fintype
  rw [tsum_fintype]
  refine (tendsto_finsetSum Finset.univ (fun i _ =>
    (hc i.val i.property).mul_const (F i.property.choose))).congr' ?_
  filter_upwards with T
  rw [section_card,Finset.sum_filter,orbit_sum hN,tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [section_card,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v hv
  have hv' := (Finset.mem_filter.mp hv).2
  rw [← i.property.choose_spec] at hv'
  simp [hF,allowed_orbit (A := A) hv']

end SharpDistanceProfilesRationalPointsSpheres
