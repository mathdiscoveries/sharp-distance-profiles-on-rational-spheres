/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Projection

/-!
# Right translations by integral motions

The principal congruence kernel is normal in the integral group.
Right multiplication on cosets commutes with every left translation.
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
local notation "realM" => (RingHom.mapMatrix (Int.castRingHom ℝ))
local notation "Q" d:max N:max => Quotient (cosetRel d N)

theorem gamma_normal {g b : Mat d} (hg : g ∈ gamma d 1) (hb : b ∈ gamma d N) :
    g.adjugate * b * g ∈ gamma d N := by
  obtain ⟨P,hp,_,hd⟩ := integral_motion hg
  obtain ⟨R,hr,hr',_⟩ := integral_motion hb
  have he : realM (P.adjugate * R * P) = g.adjugate * b * g := by
    rw [map_mul,map_mul,(Int.castRingHom ℝ).map_adjugate,hp,hr]
  rw [← he]
  apply gamma_of_cast
  · rw [he]
    exact motion_comp ⟨_,motion_comp ⟨_,(gamma_adj hg).1⟩ ⟨_,hb.1⟩⟩ ⟨_,hg.1⟩
  · rw [map_mul,map_mul,hr',mul_one,← map_mul,adjugate_mul,hd,one_smul,map_one]

theorem right_translate (N : ℕ) {g : Mat d} (hg : g ∈ gamma d 1) :
    ∃ f : Q d N → Q d N, Measurable f ∧ ∀ h : motions d,
      f (Quotient.mk _ h) = Quotient.mk _ ⟨_,motion_comp h ⟨_,hg.1⟩⟩ := by
  let r (h : motions d) : motions d := ⟨_,motion_comp h ⟨_,hg.1⟩⟩
  have he (h k : motions d) (hk : (cosetRel d N).r h k) :
      Quotient.mk (cosetRel d N) (r h) = Quotient.mk _ (r k) := by
    obtain ⟨b,hb,he⟩ := coset_factor (Quotient.sound hk)
    rw [← coset_mul (gamma_normal hg hb) (r h)]
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    change h.val * g * (g.adjugate * b * g) = k.val * g
    rw [← mul_assoc,← mul_assoc, mul_assoc h.val g, mul_adjugate,hg.1.1,one_smul,
      mul_one,he]
  refine ⟨Quotient.lift (fun h => Quotient.mk _ (r h)) he,?_,fun _ => rfl⟩
  intro S hS
  apply measurableSet_quotient.mpr
  have hr : Continuous r := Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _
  exact hr.measurable (measurableSet_quotient.mp hS)

theorem left_pull (a h : motions d) (S : Set (Q d N)) :
    Quotient.mk _ h ∈ pullEvent a S ↔ Quotient.mk _ ⟨_,motion_comp a h⟩ ∈ S := by
  constructor
  · rintro ⟨u,v,he,he',hv⟩
    obtain ⟨b,hb,hb'⟩ := coset_factor he.symm
    rw [← coset_mul hb ⟨_,motion_comp a h⟩]
    have e : a.val * h.val * b = v.val := by rw [mul_assoc,hb',he']
    exact (show (⟨_,motion_comp ⟨_,motion_comp a h⟩ ⟨_,hb.1⟩⟩ : motions d) = v
      from Subtype.ext e).symm ▸ hv
  · exact fun hh => ⟨h,_,rfl,rfl,hh⟩

theorem translated_probability (μ : Measure (Quotient (cosetRel d N))) [IsProbabilityMeasure μ]
    (hi : ∀ (a : motions d) (E : Set (Quotient (cosetRel d N))),
      MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E)
    {g : Mat d} (hg : g ∈ gamma d 1)
    {f : Q d N → Q d N} (hf : Measurable f)
    (he : ∀ h : motions d, f (Quotient.mk _ h) = Quotient.mk _ ⟨_,motion_comp h ⟨_,hg.1⟩⟩) :
    IsProbabilityMeasure (μ.map f) ∧ ∀ (a : motions d) (E : Set (Q d N)),
      MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ.map f (pullEvent a E) = μ.map f E := by
  refine ⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance,?_⟩
  intro a E hE
  have hm := (hi a E hE).1
  refine ⟨hm,?_⟩
  have eq : f ⁻¹' pullEvent a E = pullEvent a (f ⁻¹' E) := by
    ext q
    induction q using Quotient.inductionOn with
    | _ h =>
      rw [mem_preimage,he,left_pull,left_pull,mem_preimage,he]
      have e : (⟨_,motion_comp a ⟨_,motion_comp h ⟨_,hg.1⟩⟩⟩ : motions d) =
          ⟨_,motion_comp ⟨_,motion_comp a h⟩ ⟨_,hg.1⟩⟩ :=
        Subtype.ext (mul_assoc a.val h.val g).symm
      rw [e]
  rw [Measure.map_apply hf hm,Measure.map_apply hf hE,eq,(hi a _ (hf hE)).2]

end SharpDistanceProfilesRationalPointsSpheres
