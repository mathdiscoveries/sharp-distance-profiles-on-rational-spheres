/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Cone
public import Mathlib.Data.Int.GCD

/-!
# Rigidity of rational directions

Primitivity fixes the scale on each future ray, so the only zero pairing
with a given center comes from that center itself.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

theorem direction_injective : Function.Injective (direction (d := d)) := by
  intro v w h
  have eq : ∀ k, v.val k * w.val (Fin.last (d+1)) = w.val k * v.val (Fin.last (d+1)) := by
    intro k
    refine Fin.lastCases (mul_comm _ _) (fun i => ?_) k
    have hi : (v.val i.castSucc : ℝ) / height v = (w.val i.castSucc : ℝ) / height w :=
      congrArg (fun x => x i) h
    have e := (div_eq_div_iff (ht_pos v).ne' (ht_pos w).ne').mp hi
    unfold height at e
    exact_mod_cast e
  obtain ⟨g,a,b,hg,hab,hv,hw⟩ := Int.exists_gcd_one'
    (Int.gcd_pos_of_ne_zero_left (w.val (Fin.last (d+1))) v.property.1.ne')
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  have he (k) : v.val k * b = w.val k * a := by
    apply mul_right_cancel₀ hg'.ne'
    rw [mul_assoc, mul_assoc, ← hv, ← hw, eq]
  have ha : a.natAbs = 1 := by
    apply v.property.2.2
    intro k
    rw [Int.natCast_natAbs, abs_dvd]
    apply Int.dvd_of_dvd_mul_left_of_gcd_one _ hab
    rw [he]
    exact dvd_mul_left _ _
  have hb : b.natAbs = 1 := by
    apply w.property.2.2
    intro k
    rw [Int.natCast_natAbs, abs_dvd]
    apply Int.dvd_of_dvd_mul_left_of_gcd_one _ ((Int.gcd_comm b a).trans hab)
    rw [← he]
    exact dvd_mul_left _ _
  have ha' : 0 < a := pos_of_mul_pos_left (show 0 < a * (g : ℤ) by rw [← hv]; exact v.property.1) hg'.le
  have hb' : 0 < b := pos_of_mul_pos_left (show 0 < b * (g : ℤ) by rw [← hw]; exact w.property.1) hg'.le
  ext k
  simpa [show a = 1 by omega, show b = 1 by omega] using he k

theorem positive_pairing {v w : primitive d} (h : v ≠ w) : 0 < pairing v w := by
  refine lt_of_le_of_ne (pairing_nonneg _ _) fun hz => h (direction_injective ?_)
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [chord_pairing, ← hz]
  simp

end SharpDistanceProfilesRationalPointsSpheres
