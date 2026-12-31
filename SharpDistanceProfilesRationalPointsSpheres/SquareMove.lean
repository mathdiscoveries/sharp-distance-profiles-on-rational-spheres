/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.MeanStationary

/-!
# Transporting squared mass

Use a small multiple of the total mass and a fixed multiple of the
energy to pay for the lack of exact invariance.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem bounded_int {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
    (hm : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) : Integrable f μ :=
  (integrable_const B).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb x))

theorem square_int {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
    (hm : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Integrable (fun x => f x ^ 2) μ :=
  bounded_int (hm.pow_const 2) (B := B^2) fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb _) _

theorem square_move (μ : Measure X) [IsProbabilityMeasure μ] {g : X → X}
    (hg : MeasurePreserving g μ μ) {f : X → ℝ} (hm : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) {U : Set X} (hu : MeasurableSet U) :
    (∫ x in g ⁻¹' U, f x ^ 2 ∂μ) ≤ (∫ x in U, f x ^ 2 ∂μ) +
      ((∫ x, f x ^ 2 ∂μ)/100 + 101*(∫ x, (f (g x)-f x)^2 ∂μ)) := by
  have hf := square_int (μ := μ) hm hb
  have ht : Integrable (fun x => f (g x)^2) μ := hg.integrable_comp_of_integrable hf
  have he : Integrable (fun x => (f (g x)-f x)^2) μ :=
    square_int ((hm.comp hg.measurable).sub hm) (B := B+B)
      fun x => (abs_sub _ _).trans (add_le_add (hb _) (hb _))
  have H : (∫ x in g ⁻¹' U, f (g x)^2 ∂μ) = ∫ x in U, f x ^ 2 ∂μ := by
    have hr := hg.restrict_preimage hu
    have e := integral_map hr.measurable.aemeasurable
      ((hm.pow_const 2).aestronglyMeasurable (μ := (μ.restrict (g ⁻¹' U)).map g))
    rw [hr.map_eq] at e
    exact e.symm
  have P : (∫ x in g ⁻¹' U, f x ^ 2 ∂μ) ≤
      ∫ x in g ⁻¹' U, f (g x)^2 + (f x^2 / 100 + 101*(f (g x)-f x)^2) ∂μ := by
    refine integral_mono hf.integrableOn
      (ht.add ((hf.div_const _).add (he.const_mul _))).integrableOn fun x => ?_
    change f x ^ 2 ≤ f (g x)^2 + (f x^2 / 100 + 101*(f (g x)-f x)^2)
    nlinarith [sq_nonneg (100*(f (g x)-f x)+f x)]
  have hi : Integrable (fun x => f x^2 / 100 + 101*(f (g x)-f x)^2) μ :=
    (hf.div_const _).add (he.const_mul _)
  rw [integral_add ht.integrableOn hi.integrableOn,
    H,integral_add (hf.div_const _).integrableOn (he.const_mul _).integrableOn,
    integral_div,integral_const_mul] at P
  exact P.trans (add_le_add le_rfl (add_le_add
    (div_le_div_of_nonneg_right (setIntegral_le_integral hf (ae_of_all _ fun _ => sq_nonneg _))
      (by norm_num)) (mul_le_mul_of_nonneg_left
        (setIntegral_le_integral he (ae_of_all _ fun _ => sq_nonneg _)) (by norm_num))))

theorem square_union (μ : Measure X) {f : X → ℝ}
    (hf : Integrable (fun x => f x ^ 2) μ) {U V : Set X} (hu : MeasurableSet U) :
    (∫ x in U ∪ V, f x ^ 2 ∂μ) ≤ (∫ x in U, f x ^ 2 ∂μ) + ∫ x in V, f x ^ 2 ∂μ := by
  rw [add_comm,← show V \ U ∪ U = U ∪ V by ext; simp; tauto] 
  rw [setIntegral_union disjoint_sdiff_left hu hf.integrableOn hf.integrableOn]
  exact add_le_add (setIntegral_mono_set hf.integrableOn (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ fun _ h => h.1)) le_rfl

end SharpDistanceProfilesRationalPointsSpheres
