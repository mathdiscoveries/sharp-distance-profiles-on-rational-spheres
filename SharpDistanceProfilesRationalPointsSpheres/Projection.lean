/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.RayEvents
public import SharpDistanceProfilesRationalPointsSpheres.Congruence

/-!
# Passing local stability to the quotient

Right multiplication by a congruence matrix preserves the projection.
The quotient map is open, so local bounds holding for all sufficiently
large heights pass to neighborhoods of a coset.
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

theorem coset_mul {b : Mat d} (hb : b ∈ gamma d N) (g : motions d) :
    Quotient.mk (cosetRel d N) ⟨_,motion_comp g ⟨b,hb.1⟩⟩ =
      Quotient.mk (cosetRel d N) g := by
  apply Quotient.sound
  change (fun c => g.val * b * c) '' gamma d N = (fun c => g.val * c) '' gamma d N
  apply Subset.antisymm
  · rintro _ ⟨c,hc,rfl⟩
    exact ⟨b*c,gamma_mul hb hc,(mul_assoc _ _ _).symm⟩
  · rintro _ ⟨c,hc,rfl⟩
    refine ⟨_,gamma_mul (gamma_adj hb) hc,?_⟩
    change g.val * b * (b.adjugate * c) = g.val * c
    rw [mul_assoc,← mul_assoc b,mul_adjugate,hb.1.1,one_smul,one_mul]

theorem coset_open (d N : ℕ) : IsOpenMap (Quotient.mk (cosetRel d N)) := by
  intro U hu
  change IsOpen (Quotient.mk (cosetRel d N) ⁻¹' (Quotient.mk (cosetRel d N) '' U))
  apply isOpen_iff_mem_nhds.mpr
  rintro g ⟨h,hh,he⟩
  obtain ⟨b,hb,he'⟩ := coset_factor he.symm
  let f : motions d → motions d := fun a => ⟨_,motion_comp a ⟨b,hb.1⟩⟩
  have hc : Continuous f := Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _
  have hf : f g ∈ U := (show f g = h from Subtype.ext he').symm ▸ hh
  exact mem_of_superset (hc.continuousAt.preimage_mem_nhds (hu.mem_nhds hf))
    (fun a ha => ⟨f a,ha,coset_mul hb a⟩)

theorem project_eventual (q : Quotient (cosetRel d N)) (E : ℝ → Set (Quotient (cosetRel d N)))
    (h : ∀ᶠ p in 𝓝 q.out ×ˢ (atTop : Filter ℝ), Quotient.mk (cosetRel d N) p.1 ∈ E p.2) :
    ∀ᶠ p in 𝓝 q ×ˢ (atTop : Filter ℝ), p.1 ∈ E p.2 := by
  obtain ⟨f,hf,k,hk,he⟩ := eventually_prod_iff.mp h
  refine eventually_prod_iff.mpr ⟨fun z => z ∈ Quotient.mk (cosetRel d N) '' interior {a | f a},
    ?_,k,hk,?_⟩
  · exact ((coset_open d N) _ isOpen_interior).mem_nhds
      ⟨q.out,mem_interior_iff_mem_nhds.mpr hf,Quotient.out_eq _⟩
  · rintro _ ⟨a,ha,rfl⟩ T hT
    exact he (interior_subset ha) hT

end SharpDistanceProfilesRationalPointsSpheres
