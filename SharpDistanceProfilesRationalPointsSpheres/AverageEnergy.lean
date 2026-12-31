/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.AverageSquare

/-!
# Energy of bounded tests under a probability average

The error in the mean value property controls the total energy
up to an arbitrarily small multiple of the squared norm.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem average_energy (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {b : Y → X → X} (hc : Measurable (Function.uncurry b))
    (hp : ∀ a, MeasurePreserving (b a) μ μ)
    {f : X → ℝ} (hm : Measurable f) {B : ℝ} (hb : ∀ q, |f q| ≤ B) :
    let E := fun q => ∫ a, (f (b a q) - f q)^2 ∂ν
    Measurable E ∧ Integrable E μ ∧
    ∀ C : ℝ, 0 < C → C*(∫ q, E q ∂μ) ≤ (∫ q, f q^2 ∂μ)/2 +
      2*C^2*(∫ q, ((∫ a, f (b a q) ∂ν)-f q)^2 ∂μ) := by
  intro E
  have h₁ : Measurable (Function.uncurry fun a q => f (b a q) - f q) :=
    (hm.comp hc).sub (hm.comp measurable_snd)
  have h₂ : Integrable (Function.uncurry fun a q => (f (b a q)-f q)^2) (ν.prod μ) :=
    square_int h₁ (B := B+B) fun p => (abs_sub _ _).trans (add_le_add (hb _) (hb _))
  have me : Measurable E := (h₁.pow_const 2).stronglyMeasurable.integral_prod_left'.measurable
  have ie : Integrable E μ := h₂.integral_prod_right
  refine ⟨me,ie,?_⟩
  intro C _hC
  let F := fun q => ∫ a, f (b a q) ∂ν
  let H := fun q => ∫ a, f (b a q)^2 ∂ν
  have ih : Integrable (Function.uncurry fun a q => f (b a q)^2) (ν.prod μ) :=
    square_int (hm.comp hc) fun _ => hb _
  have HH : (∫ q, H q ∂μ) = ∫ q, f q^2 ∂μ := by
    unfold H
    rw [← integral_integral_swap ih]
    simp_rw [show ∀ a, (∫ q, f (b a q)^2 ∂μ) = ∫ q, f q^2 ∂μ from
      fun a => preserve_integral (hp a) (hm.pow_const 2)]
    simp
  have mf : Measurable F := (hm.comp hc).stronglyMeasurable.integral_prod_left'.measurable
  have hF (q) : |F q| ≤ B := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have ht : Integrable (fun a => f (b a q)) ν :=
      bounded_int (hm.comp (hc.comp (measurable_id.prodMk measurable_const))) fun _ => hb _
    simpa using integral_mono ht.norm (integrable_const B)
      (fun a => (Real.norm_eq_abs _).trans_le (hb (b a q)))
  have id' : Integrable (fun q => (F q - f q)^2) μ :=
    square_int (mf.sub hm) (B := B+B) fun _ => (abs_sub _ _).trans (add_le_add (hF _) (hb _))
  have iH : Integrable H μ := ih.integral_prod_right
  have iq := square_int (μ := μ) hm hb
  have le (q) : C*E q ≤ C*H q - C*f q^2 + f q^2/2 + 2*C^2*(F q-f q)^2 := by
    have ht : Measurable (fun a => f (b a q)) :=
      hm.comp (hc.comp (measurable_id.prodMk measurable_const))
    have ht' := bounded_int (μ := ν) ht fun _ => hb _
    have ht'' := square_int (μ := ν) ht fun _ => hb _
    have ht''' : Integrable (fun a => f (b a q)^2 - 2*f (b a q)*f q) ν :=
      ht''.sub ((ht'.const_mul 2).mul_const _)
    have hq : E q = H q - 2*F q*f q + f q^2 := by
      unfold E H F
      simp_rw [sub_sq]
      rw [integral_add ht''' (integrable_const _),integral_sub ht'' ((ht'.const_mul _).mul_const _),
        integral_mul_const,integral_const_mul,integral_const,probReal_univ,one_smul]
    rw [hq]
    linarith only [sq_nonneg (f q + 2*C*(F q-f q))]
  have hs : Integrable (fun q => C*H q - C*f q^2) μ := (iH.const_mul _).sub (iq.const_mul _)
  have hs' : Integrable (fun q => C*H q - C*f q^2 + f q^2/2) μ := hs.add (iq.div_const _)
  have L := integral_mono (ie.const_mul C) (hs'.add (id'.const_mul (2*C^2))) le
  simp only [Pi.add_apply] at L
  rw [integral_const_mul,integral_add hs' (id'.const_mul _),integral_add hs (iq.div_const _),
    integral_sub (iH.const_mul _) (iq.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_div,HH,sub_self,zero_add] at L
  exact L

end SharpDistanceProfilesRationalPointsSpheres
