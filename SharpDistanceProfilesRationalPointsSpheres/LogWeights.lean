/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.FrozenOrbits
public import SharpDistanceProfilesRationalPointsSpheres.RadialComparison

/-!
# Critical weights by orbit

The logarithmic coefficient follows from the radial moment identity.
A constant term for the logarithmically weighted count on each orbit
then gives one for the sum of the critical profile weights.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology

theorem logarithmic_weights (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {α : ℝ} (hα : α ∈ Ico (0:ℝ) 1)
    (hg : ∀ i ∈ range (orbit (d := d) N), ∃ b : ℝ, Tendsto (fun T : ℝ =>
      (∑ v ∈ ((finite_section T).toFinset.filter (· ∈ i)), ((height v)^d)⁻¹) -
      d * density i * Real.log T) atTop (𝓝 b)) :
    ∃ C : ℝ, Tendsto (fun T : ℝ =>
      (∑ v ∈ (finite_section (d := d) T).toFinset, weight A α d v) -
      (d * fixedK A α / 2) * Real.log T) atTop (𝓝 C) := by
  let I := ↥(range (orbit (d := d) N))
  let _ : Fintype I := (finite_orbits d hN).fintype
  let J := fun i : I => radialMoment d (spectrum A i.property.choose) α
    (allowed A i.property.choose ∧ α = 0) d
  have h (i : I) := hg i.val i.property
  choose b h using h
  refine ⟨∑ i, b i * J i,?_⟩
  simp_rw [orbit_sum hN,fixedK,tailK,tsum_fintype,Finset.mul_sum,Finset.sum_div,
    Finset.sum_mul,← Finset.sum_sub_distrib]
  apply tendsto_finsetSum
  intro i _
  apply ((h i).mul_const (J i)).congr'
  refine Eventually.of_forall fun T => ?_
  dsimp only
  rw [sub_mul,Finset.sum_mul,fixed_orbit_integral hd hN ha _ hα]
  congr 1
  · refine Finset.sum_congr rfl fun v hv => ?_
    have hi := (Finset.mem_filter.mp hv).2
    rw [← i.property.choose_spec] at hi
    obtain ⟨hx,hy⟩ := (orbit_spectra hd hN ha i.property.choose).2 v hi
    simp only [weight,hx,hy,show -((d:ℝ)+d)/2 = -(d:ℝ) by ring,
      Real.rpow_neg (ht_pos v).le,Real.rpow_natCast,J]
  · have hd' : (0:ℝ) < d := by exact_mod_cast hd
    unfold J
    field_simp

end SharpDistanceProfilesRationalPointsSpheres
