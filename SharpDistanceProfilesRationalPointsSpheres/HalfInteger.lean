/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Cone

/-!
# Half-integral obstruction

A scaled projection with bounded transverse error and sufficiently
large norm cannot meet an integral coordinate at the chosen scales.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


theorem half_integer_obstruction (m : ℕ) (u : ℤ) {s B y l : ℝ}
    (hs : s = (m : ℝ) + 1/2) (hb : 8*B^2+1 ≤ s)
    (hl : l ∈ Icc (0 : ℝ) 1) (hu : (u : ℝ) = l*y)
    (hy : |y| ≤ s+1/8) (hm : s^2 ≤ l*(y^2+B^2)) : False := by
  have he : (u.natAbs : ℝ) = l*|y| := by
    rw [Nat.cast_natAbs,Int.cast_abs,hu,abs_mul,abs_of_nonneg hl.1]
  have hu' : (u.natAbs : ℝ) ≤ s+1/8 := by
    rw [he]
    exact (mul_le_of_le_one_left (abs_nonneg _) hl.2).trans hy
  have hle : u.natAbs ≤ m := by
    by_contra! hn
    have h : (m : ℝ)+1 ≤ u.natAbs := by exact_mod_cast hn
    linarith
  have hsq : s^2 ≤ (u.natAbs : ℝ)*(s+1/8) + B^2 := by
    refine hm.trans ?_
    rw [mul_add]
    apply add_le_add _ (mul_le_of_le_one_left (sq_nonneg _) hl.2)
    rw [he,mul_assoc,← sq_abs]
    exact mul_le_mul_of_nonneg_left (by rw [sq]; gcongr) hl.1
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hle)
    (show 0 ≤ s+1/8 by linarith [abs_nonneg y])
  rw [hs] at h hsq hb
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

end SharpDistanceProfilesRationalPointsSpheres
