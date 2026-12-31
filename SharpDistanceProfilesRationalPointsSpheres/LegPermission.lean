/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.BitSplit
public import SharpDistanceProfilesRationalPointsSpheres.Congruence

/-!
# Permission tests for sheared legs

Both divisibility tests factor through reduction modulo the common
level, including exponent zero and the full level.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


theorem level_divisibility {l j : ℕ} (hl : l ≤ j) (x y : ℤ)
    (h : (x : ZMod (2^j)) = (y : ZMod (2^j))) :
    (2:ℤ)^l ∣ x ↔ (2:ℤ)^l ∣ y := by
  have e := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  push_cast at e
  have eh : (2:ℤ)^l ∣ y - x := dvd_trans (pow_dvd_pow _ hl) e
  exact ⟨fun h => by simpa using dvd_add eh h,fun h => by simpa using dvd_sub h eh⟩

theorem leg_permission (i k : Fin 3) {l r j : ℕ} (hl : l ≤ j) (hr : r ≤ j) (m : ℤ) :
    ∃ C : Set (Fin 4 → ZMod (2^j)), ∀ v : primitive 2,
      legIndicator i k l r m v = if allowed C v then 1 else 0 := by
  let f (v : primitive 2) := fun b => (v.val b : ZMod (2^j))
  let X (v : primitive 2) := v.val i.castSucc + 2*m*(v.val 3-v.val k.castSucc)
  let Y (v : primitive 2) := v.val k.castSucc +
    (2*m*v.val i.castSucc + 2*m^2*(v.val 3-v.val k.castSucc))
  let S := {v | (2:ℤ)^l ∣ X v ∧ (2:ℤ)^r ∣ Y v}
  refine ⟨f '' S,fun v => ?_⟩
  have eq : v ∈ S ↔ allowed (f '' S) v := by
    refine ⟨fun hv => ⟨v,hv,rfl⟩,?_⟩
    rintro ⟨w,hw,he⟩
    have h (b) : (w.val b : ZMod (2^j)) = (v.val b : ZMod (2^j)) := congrFun he b
    have hx : (X w : ZMod (2^j)) = (X v : ZMod (2^j)) := by simp [X,h]
    have hy : (Y w : ZMod (2^j)) = (Y v : ZMod (2^j)) := by simp [Y,h]
    exact ⟨(level_divisibility hl _ _ hx).mp hw.1,(level_divisibility hr _ _ hy).mp hw.2⟩
  by_cases hv : v ∈ S
  · rw [ite_eq_left (eq.mp hv)]
    exact ite_eq_left (show (2:ℤ)^l ∣ X v ∧ (2:ℤ)^r ∣ Y v from hv)
  · rw [ite_eq_right (mt eq.mpr hv)]
    exact ite_eq_right (show ¬ ((2:ℤ)^l ∣ X v ∧ (2:ℤ)^r ∣ Y v) from hv)

end SharpDistanceProfilesRationalPointsSpheres
