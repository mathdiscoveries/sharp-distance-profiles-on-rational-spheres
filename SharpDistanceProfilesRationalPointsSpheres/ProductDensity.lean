/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.HaarMixing

/-!
# Absolute continuity from a group factorization

Fubini first gives a generic middle factor in a three-factor product.
Absorbing it on the two sides only translates the subgroup variables.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open MeasureTheory.Measure

theorem product_density {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (P K : Subgroup H) (η : Measure H) [η.IsMulLeftInvariant] [η.IsMulRightInvariant]
    [SFinite η] [NeZero η] (ν : Measure P) (κ : Measure K)
    [SFinite ν] [SFinite κ] [ν.IsMulLeftInvariant] [κ.IsMulLeftInvariant]
    (hf : ∀ g : H, ∃ p : P, ∃ k : K, g = p.val * k.val⁻¹) :
    (ν.prod κ).map (fun z => z.1.val * z.2.val⁻¹) ≪ η := by
  refine AbsolutelyContinuous.mk fun E he hn => ?_
  have hm : Measurable (fun z : H × (P × K) => z.2.1.val * z.1 * z.2.2.val⁻¹) := by
    fun_prop
  have h : ∀ᵐ g ∂η, ∀ᵐ z : P × K ∂ν.prod κ, z.1.val*g*z.2.val⁻¹ ∉ E := by
    apply (Measure.ae_ae_comm (μ := η) (ν := ν.prod κ)
      (p := fun g z => z.1.val*g*z.2.val⁻¹ ∉ E) (hm he.compl)).mpr
    refine ae_of_all _ fun z => ?_
    have ha : ∀ᵐ x ∂η, x ∉ E := by simpa [ae_iff] using hn
    exact (measurePreserving_mul_left η z.1.val).quasiMeasurePreserving.ae
      ((measurePreserving_mul_right η z.2.val⁻¹).quasiMeasurePreserving.ae ha)
  obtain ⟨g,hg⟩ := h.exists
  obtain ⟨p,k,rfl⟩ := hf g
  have : BorelSpace P := inferInstanceAs (BorelSpace (Subtype (· ∈ P)))
  have : BorelSpace K := inferInstanceAs (BorelSpace (Subtype (· ∈ K)))
  have : MeasurableMul₂ P :=
    ⟨((measurable_subtype_coe.comp measurable_fst).mul
      (measurable_subtype_coe.comp measurable_snd)).subtype_mk⟩
  have : MeasurableMul₂ K :=
    ⟨((measurable_subtype_coe.comp measurable_fst).mul
      (measurable_subtype_coe.comp measurable_snd)).subtype_mk⟩
  have he' : ∀ᵐ z : P × K ∂ν.prod κ, z.1.val*z.2.val⁻¹ ∉ E := by
    refine Measure.ae_prod_iff_ae_ae (show MeasurableSet {z : P × K | z.1.val*z.2.val⁻¹ ∉ E}
      from (show Measurable (fun z : P × K => z.1.val*z.2.val⁻¹) by fun_prop) he.compl) |>.mpr ?_
    filter_upwards [(quasiMeasurePreserving_mul_right ν p⁻¹).ae (Measure.ae_ae_of_ae_prod hg)]
      with z hz
    filter_upwards [(quasiMeasurePreserving_mul_right κ k⁻¹).ae hz] with y hy
    change (z*p⁻¹).val * (p.val*k.val⁻¹) * (y*k⁻¹).val⁻¹ ∉ E at hy
    simpa [mul_assoc] using hy
  rw [Measure.map_apply (by fun_prop) he]
  simpa [ae_iff,Set.preimage] using he'

end SharpDistanceProfilesRationalPointsSpheres
