/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.FrozenOrbits

/-!
# Total density by partition into congruence orbits

A single normalized count of all primitive points suffices to determine
the sum for every level at which the individual limits exist.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology

theorem section_card (i : Set (primitive d)) (T : ℝ) :
    scaledCount i T =
      ∑ _v ∈ (finite_section T).toFinset.filter (· ∈ i), (T^d)⁻¹ := by
  have he : {v ∈ i | height v ≤ T} =
      ↑((finite_section T).toFinset.filter (· ∈ i)) := by
    ext v
    simp [and_comm]
  rw [scaledCount,he,Set.ncard_coe_finset,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]

theorem total_density (hN : 1 ≤ N)
    (hc : ∀ i ∈ range (orbit (d := d) N), Tendsto (scaledCount i) atTop (𝓝 (density i)))
    {c : ℝ} (h : Tendsto (scaledCount (d := d) univ) atTop (𝓝 c)) :
    (∑' i : ↥(range (orbit (d := d) N)), density i.val) = c := by
  let : Fintype (↥(range (orbit (d := d) N))) := (finite_orbits d hN).fintype
  apply tendsto_nhds_unique _ h
  have he (T : ℝ) : scaledCount (d := d) univ T =
      ∑ i : ↥(range (orbit (d := d) N)), scaledCount i.val T := by
    simp only [section_card,mem_univ,Finset.filter_true]
    rw [orbit_sum hN,tsum_fintype]
  rw [tsum_fintype]
  simp_rw [show scaledCount (d := d) univ = _ from funext he]
  exact tendsto_finsetSum _ fun i _ => hc i.val i.property

end SharpDistanceProfilesRationalPointsSpheres
