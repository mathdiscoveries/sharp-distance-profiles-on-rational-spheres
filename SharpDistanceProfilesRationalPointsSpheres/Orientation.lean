/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Primitive

/-!
# Orientation of a Lorentz isometry

A marked pair of future rays fixes the time orientation. Use the
image of the time axis to test the signs on all other null rays.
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

theorem time_sign {x y : Ix d → ℝ} (hx : lorentz d x x = 0) (hy : 0 < lorentz d y y) :
    0 < lorentz d x y ↔ 0 < x (last d) * y (last d) := by
  by_cases hz : x = 0
  · simp [hz,lorentz]
  have hp := sq_pos_of_ne_zero (null_height_ne hz hx)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin (d+1) => x i.castSucc) (fun i => y i.castSucc)
  unfold lorentz at hx hy ⊢
  have he : ∑ i : Fin (d+1), x i.castSucc ^ 2 = x (last d) ^ 2 := by
    simpa only [sq] using (sub_eq_zero.mp hx).symm
  have hl : ∑ i : Fin (d+1), y i.castSucc ^ 2 < y (last d) ^ 2 := by
    simpa only [sq] using sub_pos.mp hy
  rw [he] at h
  have ht := h.trans_lt (mul_lt_mul_of_pos_left hl hp)
  rw [← mul_pow] at ht
  have hu := (sq_lt_sq).mp ht
  rcases le_or_gt (x (last d)*y (last d)) 0 with ha | ha
  · rw [abs_of_nonpos ha] at hu
    exact iff_of_false (not_lt.mpr (sub_nonpos.mpr (by linarith [(abs_lt.mp hu).1]))) ha.not_gt
  · rw [abs_of_pos ha] at hu
    exact iff_of_true (sub_pos.mpr (abs_lt.mp hu).2) ha

theorem time_orientation {g : Mat d} {v : Ix d → ℝ}
    (hg : ∀ x y, lorentz d (g *ᵥ x) (g *ᵥ y) = lorentz d x y)
    (hv : future d v) (hw : future d (g *ᵥ v)) :
    ∀ x, future d (g *ᵥ x) ↔ future d x := by
  let e : Ix d → ℝ := Pi.single (last d) 1
  have he (x : Ix d → ℝ) : lorentz d x e = x (last d) := by
    simp [lorentz,e,Fin.castSucc_ne_last]
  have hy : 0 < lorentz d (g *ᵥ e) (g *ᵥ e) := by
    rw [hg,he]
    simp [e]
  have ha := time_sign hw.2 hy
  rw [hg,he] at ha
  have hp := pos_of_mul_pos_right (ha.mp hv.1) hw.1.le
  intro x
  unfold future
  rw [hg]
  by_cases hx : lorentz d x x = 0
  · have ht := time_sign ((hg x x).trans hx) hy
    rw [hg,he,mul_pos_iff_of_pos_right hp] at ht
    rw [ht]
  · simp [hx]

end SharpDistanceProfilesRationalPointsSpheres
