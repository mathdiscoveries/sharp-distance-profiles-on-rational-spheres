/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Adapted

/-!
# Independent adjustments to the two even coordinates

Each adjustment changes a single bit in the affected leg when its
lower bits vanish. A change of the leading coefficient by a multiple
of four does not disturb that test.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


theorem avoid_leg {k : ℕ} (z t u w n r s : ℤ)
    (hu : u % 2 = 1) (hw : w % 2 = 0) (hn : (2:ℤ)^k ∣ n) :
    ∃ a : ℤ, (a = 0 ∨ a = 1) ∧ ∀ C x y : ℤ, C % 4 = 1 → Odd x →
      ¬ 4 * (2:ℤ)^k ∣ C*z + n*t + (2:ℤ)^k*(r+2*a*x)*u + (2:ℤ)^k*(s+2*y)*w := by
  let m : ℤ := 2^k
  let b := z + n*t + m*r*u + m*s*w
  have reduce (a C x y : ℤ) (hC : C % 4 = 1)
      (hd : 4*m ∣ C*z + n*t + m*(r+2*a*x)*u + m*(s+2*y)*w) :
      4*m ∣ b + 2*m*a*x*u := by
    have hc : Odd C := Int.odd_iff.mpr (by omega)
    have hh : m ∣ C*z := by
      have H := (dvd_mul_left m 4).trans hd
      exact (dvd_add_left (dvd_mul_of_dvd_left hn t)).mp
        ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right m _) _)).mp
        ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right m _) _)).mp H))
    obtain ⟨Z,hz⟩ := (Int.isCoprime_two_left.mpr hc).pow_left.dvd_of_dvd_mul_left hh
    obtain ⟨W,hW⟩ := Int.dvd_of_emod_eq_zero hw
    obtain ⟨D,hD⟩ := (show (4:ℤ) ∣ C-1 by omega)
    obtain ⟨l,hl⟩ := hd
    refine ⟨l-D*Z-y*W,?_⟩
    change z = m*Z at hz
    dsimp [b]
    rw [hz,hW,sub_eq_iff_eq_add.mp hD] at hl
    rw [hz,hW]
    linear_combination hl
  by_cases h : 4*m ∣ b
  · refine ⟨1,.inr rfl,?_⟩
    intro C x y hc hx hd
    have ha := (dvd_add_right h).mp (reduce 1 C x y hc hd)
    have hm : 2*m ≠ 0 := by unfold m; positivity
    have he : 2*m*2 ∣ 2*m*(x*u) := by
      convert ha using 1 <;> ring
    have he' := (mul_dvd_mul_iff_left hm).mp he
    exact (Int.not_even_iff_odd.mpr (hx.mul (Int.odd_iff.mpr hu))) (even_iff_two_dvd.mpr he')
  · refine ⟨0,.inl rfl,?_⟩
    intro C x y hc hx hd
    exact h (by simpa using reduce 0 C x y hc hd)

end SharpDistanceProfilesRationalPointsSpheres
