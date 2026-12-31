/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Axial
public import SharpDistanceProfilesRationalPointsSpheres.Profiles

/-!
# Chord and transverse slope on the forward cap

For a unit vector the first coordinate determines the squared chord.
The slope exceeds the chord by at most its square on a chord ball of radius one.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1
local notation "Plane" d:max => EuclideanSpace ℝ (Fin d)
open Metric
open scoped Pointwise

theorem axial_chord {z : Space d} {F : Space d ≃ₗ[ℝ] (ℝ × Plane d)} (hf : F z = (1,0))
    (hn : ∀ x, ‖x‖^2 = (F x).1 ^ 2 + ‖(F x).2‖ ^ 2) (x : Sphere d) :
    dist x.val z ^ 2 = 2*(1-(F x.val).1) ∧ (F x.val).1 ^2 + ‖(F x.val).2‖^2 = 1 := by
  have hx := hn x.val
  rw [show ‖x.val‖ = 1 by simp,one_pow] at hx
  refine ⟨?_,hx.symm⟩
  rw [dist_eq_norm,hn,map_sub,hf]
  simp only [Prod.fst_sub,Prod.snd_sub,sub_zero]
  linarith

theorem chord_le_slope {δ u w : ℝ} (hδ : δ^2 = 2*(1-u)) (hw : u^2+w^2 = 1)
    (hu : 0 < u) (hw0 : 0 ≤ w) : δ ≤ w/u := by
  have hu1 : 0 ≤ 1-u := by nlinarith [sq_nonneg δ]
  have h : (δ*u)^2 ≤ w^2 := by
    rw [mul_pow,hδ]
    nlinarith [mul_nonneg (sq_nonneg (1-u)) (show 0 ≤ 2*u+1 by linarith)]
  rw [le_div_iff₀ hu]
  nlinarith

theorem chord_slope_error {δ u w : ℝ} (hδ : δ^2 = 2*(1-u)) (hw : u^2+w^2 = 1)
    (_hw0 : 0 ≤ w) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    1/2 ≤ u ∧ w/u - δ ≤ δ^2 := by
  have hu : 1/2 ≤ u := by nlinarith
  have hu' : u ≤ 1 := by nlinarith
  have hw' : w ≤ δ := by nlinarith [sq_nonneg (1-u)]
  refine ⟨hu,?_⟩
  rw [sub_le_iff_le_add,div_le_iff₀ (by linarith : 0 < u)]
  nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg δ),
    mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hu')]

/-- A common perturbation bound works for the two event inclusions. -/
theorem slope_profile {δ u w R a b : ℝ} (hδ : δ^2 = 2*(1-u)) (hw : u^2+w^2 = 1)
    (hw0 : 0 ≤ w) (h0 : 0 ≤ δ) (ha : 0 < a) (hab : 1 ≤ a*b)
    (hR : R ≤ a) (hx : a * δ ≤ R) (B : Set ℕ) (β : ℝ) (e : Prop) :
    1/2 ≤ u ∧ |profile B β e (a*w/u) - profile B β e (a*δ)| ≤ R^2 * b := by
  have h1 : δ ≤ 1 := by nlinarith
  obtain ⟨hu,he⟩ := chord_slope_error hδ hw hw0 h0 h1
  have hs := chord_le_slope hδ hw (by linarith) hw0
  refine ⟨hu,?_⟩
  have hl : dist (profile B β e (a*w/u)) (profile B β e (a*δ)) ≤ dist (a*w/u) (a*δ) := by
    unfold profile
    simpa using (Metric.lipschitz_infDist_pt
      (if e then insert 0 (radial B β) else radial B β)).dist_le_mul (a*w/u) (a*δ)
  rw [Real.dist_eq,Real.dist_eq] at hl
  apply hl.trans
  rw [mul_div_assoc,← mul_sub,abs_of_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hs))]
  apply (mul_le_mul_of_nonneg_left he ha.le).trans
  apply le_of_mul_le_mul_left _ ha
  have hp := pow_le_pow_left₀ (mul_nonneg ha.le h0) hx 2
  have hr := mul_le_mul_of_nonneg_left hab (sq_nonneg R)
  nlinarith

end SharpDistanceProfilesRationalPointsSpheres
