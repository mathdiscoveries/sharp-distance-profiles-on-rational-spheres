/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Ratios
public import SharpDistanceProfilesRationalPointsSpheres.Profiles

/-!
# Passing from individual centers to finitely many orbits

These results isolate the use of orbit finiteness in the threshold argument
and in making the region of vanishing uniform across centers.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


/-- A choice of representatives suffices for bounds on the spectrum. -/
theorem spectrum_representatives (hd : 1 ≤ d) (hN : 1 ≤ N)
    (ha : ∃ w, allowed A w) (hf : (range (orbit (d := d) N)).Finite) :
    ∃ S : Set (primitive d), S.Finite ∧ S.Nonempty ∧
      ∀ w, ∃ v ∈ S, spectrum A v = spectrum A w := by
  let f := orbit (d := d) N
  let rep : range f → primitive d := fun i => i.property.choose
  have hrep (i : range f) : f (rep i) = i.val := i.property.choose_spec
  have : Finite (range f) := hf.to_subtype
  obtain ⟨w,hw⟩ := ha
  refine ⟨range rep,finite_range _,⟨_,⟨⟨f w,w,rfl⟩,rfl⟩⟩,?_⟩
  intro u
  let i : range f := ⟨f u,u,rfl⟩
  have he : f (rep i) = f u := hrep i
  have hu : u ∈ f (rep i) := by
    rw [he]
    exact ⟨1,gamma_one d N,Matrix.one_mulVec _⟩
  exact ⟨rep i,mem_range_self i,((orbit_spectra hd hN ⟨w,hw⟩ (rep i)).2 u hu).2.symm⟩

theorem ratio_threshold (hd : 1 ≤ d) (hN : 1 ≤ N)
    (ha : ∃ w, allowed A w) (hf : (range (orbit (d := d) N)).Finite) :
    ∃ θ : ℝ, IsLeast (ratios A) θ ∧ 0 < θ ∧ θ < 1 := by
  obtain ⟨S,hS,hs,hr⟩ := spectrum_representatives hd hN ha hf
  choose n hn using spectrum_minimum hd hN ha
  let F := fun v => consecutive (spectrum A v) (n v)
  obtain ⟨v,hv,hmin⟩ := Set.exists_min_image S F hS hs
  refine ⟨F v,⟨⟨v,n v,rfl⟩,?_⟩,ratio_bounds (spectrum_infinite hd hN ha v) _⟩
  rintro _ ⟨w,k,rfl⟩
  obtain ⟨u,hu,he⟩ := hr w
  change F v ≤ consecutive (spectrum A w) k
  rw [← he]
  exact (hmin u hu).trans (hn u k)

theorem uniform_ray (hd : 1 ≤ d) (hN : 1 ≤ N)
    (ha : ∃ w, allowed A w) (hf : (range (orbit (d := d) N)).Finite)
    {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ v, ∀ β ∈ Icc 0 ρ, Ici R ⊆ radial (spectrum A v) β := by
  obtain ⟨S,hS,hs,hr⟩ := spectrum_representatives hd hN ha hf
  choose R hR h using fun v => radial_ray hd hN ha v hρ
  obtain ⟨v,_,hm⟩ := Set.exists_max_image S R hS hs
  refine ⟨R v,hR v,?_⟩
  intro w β hb
  obtain ⟨u,hu,he⟩ := hr w
  rw [← he]
  exact (Ici_subset_Ici.mpr (hm u hu)).trans (h u β hb)

end SharpDistanceProfilesRationalPointsSpheres
