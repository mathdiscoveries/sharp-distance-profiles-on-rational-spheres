/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.LightCone

/-!
# Events defined by transformed rays

Testing a set of real vectors for an allowed ray descends to the quotient.
Left translations can be tested on any representative.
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

/-- Quotient points whose transformed allowed set meets S. -/
def rayEvent (A : Set (Ix d → ZMod N)) (S : Set (Ix d → ℝ)) :
    Set (Quotient (cosetRel d N)) :=
  {q | ∃ g : motions d, Quotient.mk (cosetRel d N) g = q ∧
    ∃ w : primitive d, allowed A w ∧ rayImage g w ∈ S}

theorem coset_factor {g h : motions d}
    (he : Quotient.mk (cosetRel d N) g = Quotient.mk (cosetRel d N) h) :
    ∃ b ∈ gamma d N, g.val * b = h.val := by
  have eq : (fun b => g.val * b) '' gamma d N = (fun b => h.val * b) '' gamma d N :=
    Quotient.exact he
  exact (show h.val ∈ (fun b => g.val * b) '' gamma d N by
    rw [eq]
    exact ⟨1,gamma_one d N,mul_one _⟩)

theorem ray_event_mk (g : motions d) (S : Set (Ix d → ℝ)) :
    Quotient.mk (cosetRel d N) g ∈ rayEvent A S ↔
      ∃ w : primitive d, allowed A w ∧ rayImage g w ∈ S := by
  constructor
  · rintro ⟨h,he,w,ha,hw⟩
    obtain ⟨b,hb,he'⟩ := coset_factor he.symm
    obtain ⟨u,hu,hz⟩ := gamma_image hb w
    refine ⟨u,by unfold allowed; rw [hz]; exact ha,?_⟩
    unfold rayImage at *
    rwa [← he',← mulVec_mulVec,hu] at hw
  · exact fun h => ⟨g,rfl,h⟩

theorem motion_comp (a g : motions d) : a.val * g.val ∈ motions d := by
  refine ⟨by rw [det_mul,a.property.1,g.property.1,mul_one],?_,?_⟩
  · intro x y
    rw [← mulVec_mulVec,← mulVec_mulVec,a.property.2.1,g.property.2.1]
  · intro x
    rw [← mulVec_mulVec,a.property.2.2,g.property.2.2]

theorem pull_ray_event (a g : motions d) (S : Set (Ix d → ℝ)) :
    Quotient.mk (cosetRel d N) g ∈ pullEvent a (rayEvent A S) ↔
      ∃ w : primitive d, allowed A w ∧ a.val *ᵥ rayImage g w ∈ S := by
  constructor
  · rintro ⟨h,k,he,he',hk⟩
    obtain ⟨b,hb,he''⟩ := coset_factor he.symm
    obtain ⟨w,ha,hw⟩ := (ray_event_mk k S).mp hk
    obtain ⟨u,hu,hz⟩ := gamma_image hb w
    refine ⟨u,by unfold allowed; rw [hz]; exact ha,?_⟩
    unfold rayImage at *
    rwa [he',← he'',← mulVec_mulVec,← mulVec_mulVec,hu] at hw
  · rintro ⟨w,ha,hw⟩
    refine ⟨g,⟨_,motion_comp a g⟩,rfl,rfl,(ray_event_mk _ _).mpr ⟨w,ha,?_⟩⟩
    unfold rayImage at *
    rw [mulVec_mulVec] at hw
    exact hw

theorem ray_event_measurable (A : Set (Ix d → ZMod N)) {S : Set (Ix d → ℝ)}
    (hS : MeasurableSet S) : MeasurableSet (rayEvent A S) := by
  apply measurableSet_quotient.mpr
  have e : Quotient.mk (cosetRel d N) ⁻¹' rayEvent A S =
      ⋃ w : primitive d, ⋃ _ : allowed A w, (fun g : motions d => rayImage g w) ⁻¹' S := by
    ext g
    simp only [mem_preimage,mem_iUnion,ray_event_mk,exists_prop]
  rw [e]
  exact MeasurableSet.iUnion fun w => MeasurableSet.iUnion fun _ =>
    (Measurable.of_eval (f := fun g : motions d => rayImage g w) (measurable_coordinate w)) hS

end SharpDistanceProfilesRationalPointsSpheres
