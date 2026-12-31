/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Cone
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Matrix representation of the Lorentz form

The matrix identity for the form controls the determinant of a change
of frame and recovers pairings of arbitrary linear combinations from
the pairings of the columns.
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

theorem form_matrix (d : ℕ) : ∃ J : Mat d, J.det ≠ 0 ∧
    ∀ x y : Ix d → ℝ, lorentz d x y = x ⬝ᵥ (J *ᵥ y) := by
  let s := fun i : Ix d => if i = last d then (1 : ℝ) else -1
  refine ⟨diagonal s,?_,?_⟩
  · rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (by intro i _; unfold s; split <;> norm_num)
  intro x y
  unfold lorentz dotProduct
  rw [Fin.sum_univ_castSucc (n := d+1)]
  simp [mulVec_diagonal,s,Finset.sum_neg_distrib,sub_eq_add_neg,add_comm]

theorem form_change {J : Mat d} (hJ : ∀ x y : Ix d → ℝ, lorentz d x y = x ⬝ᵥ (J *ᵥ y))
    (g : Mat d) (x y : Ix d → ℝ) :
    lorentz d (g *ᵥ x) (g *ᵥ y) = x ⬝ᵥ ((gᵀ * J * g) *ᵥ y) := by
  rw [hJ,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec x,vecMul_transpose]

theorem equal_column_forms {g h : Mat d}
    (he : ∀ i j, lorentz d (g.col i) (g.col j) = lorentz d (h.col i) (h.col j)) :
    ∀ x y, lorentz d (g *ᵥ x) (g *ᵥ y) = lorentz d (h *ᵥ x) (h *ᵥ y) := by
  obtain ⟨J,_,hJ⟩ := form_matrix d
  have hm : gᵀ * J * g = hᵀ * J * h := by
    ext i j
    have e := he i j
    rw [← mulVec_single_one,← mulVec_single_one,← mulVec_single_one,← mulVec_single_one,
      form_change hJ,form_change hJ,single_dotProduct,single_dotProduct,
      mulVec_single_one,mulVec_single_one,one_mul,one_mul] at e
    exact e
  intro x y
  rw [form_change hJ,form_change hJ h,hm]

theorem form_det {g : Mat d}
    (hg : ∀ x y, lorentz d (g *ᵥ x) (g *ᵥ y) = lorentz d x y) : |g.det| = 1 := by
  obtain ⟨J,hj,hJ⟩ := form_matrix d
  have hm : gᵀ * J * g = J := by
    ext i j
    have e := hg (Pi.single i 1) (Pi.single j 1)
    rw [form_change hJ,hJ,single_dotProduct,single_dotProduct,
      mulVec_single_one,mulVec_single_one,one_mul,one_mul] at e
    exact e
  have he := congrArg Matrix.det hm
  rw [det_mul,det_mul,det_transpose,mul_right_comm] at he
  have h := mul_right_cancel₀ hj (he.trans (one_mul _).symm)
  apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs,sq,h,one_pow]

theorem form_comm (x y : Ix d → ℝ) : lorentz d x y = lorentz d y x := by
  simp only [lorentz,mul_comm]

theorem form_sub (x y z : Ix d → ℝ) :
    lorentz d (x-y) z = lorentz d x z - lorentz d y z := by
  simp only [lorentz,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  ring

theorem form_scale (a : ℝ) (x y : Ix d → ℝ) :
    lorentz d (a • x) y = a * lorentz d x y := by
  simp only [lorentz,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,mul_sub]

end SharpDistanceProfilesRationalPointsSpheres
