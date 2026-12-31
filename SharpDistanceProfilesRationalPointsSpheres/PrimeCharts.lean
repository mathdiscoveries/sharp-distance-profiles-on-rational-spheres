/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.PolarCoordinates
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.Tactic.LinearCombination

/-!
# Transverse coordinates at primes congruent to three modulo four

For a pair with vanishing pairing modulo such a prime, choose a common
signed axis so that neither height deficit vanishes modulo the prime.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


variable {p : ℕ} [Fact p.Prime]

theorem null_three (v : primitive 2) :
    v.val 3 ^ 2 = v.val 0 ^ 2 + (v.val 1 ^ 2 + v.val 2 ^ 2) := three_legs v 1

theorem pair_three (v w : primitive 2) :
    pairing v w = v.val 3 * w.val 3 - (v.val 0 * w.val 0 +
      (v.val 1 * w.val 1 + v.val 2 * w.val 2)) := by
  simp [pairing, Fin.sum_univ_succ]

/-- Detect the two transverse zeros in the exceptional chart. -/
theorem transverse_zero (hp : p % 4 = 3) (v : primitive 2)
    (h : (v.val 3 : ZMod p) ^ 2 = (v.val 0 : ZMod p) ^ 2) :
    (v.val 1 : ZMod p) = 0 ∧ (v.val 2 : ZMod p) = 0 ∧ (v.val 0 : ZMod p) ≠ 0 := by
  have hv := congrArg (fun z : ℤ => (z : ZMod p)) (null_three v)
  simp only [Int.cast_add, Int.cast_pow] at hv
  have he : (v.val 1 : ZMod p) ^ 2 + (v.val 2 : ZMod p) ^ 2 = 0 := by
    linear_combination h - hv
  have hb : (v.val 2 : ZMod p) = 0 := by
    by_contra hn
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hn (eq_neg_of_add_eq_zero_left he) hp
  have ha : (v.val 1 : ZMod p) = 0 := by simpa [hb] using he
  refine ⟨ha, hb, fun hc => ?_⟩
  have hd : (v.val 3 : ZMod p) = 0 := by simpa [hc] using h
  have h1 := v.property.2.2 p (fun i => by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    fin_cases i
    · exact hc
    · exact ha
    · exact hb
    · exact hd)
  omega

/-- Rule out different exceptional signs using the pairing. -/
theorem same_axis (hp : p % 4 = 3) (v w : primitive 2)
    (h : (pairing v w : ZMod p) = 0) :
    ((v.val 3 : ZMod p) = v.val 0 ↔ (w.val 3 : ZMod p) = w.val 0) := by
  rw [pair_three] at h
  push_cast at h
  constructor
  · intro hv
    obtain ⟨ha,hb,hc⟩ := transverse_zero hp v (congrArg (· ^ 2) hv)
    rw [hv,ha,hb] at h
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (v.val 0 : ZMod p) * (w.val 3 - (w.val 0 : ZMod p)) = 0 by
      linear_combination h)).resolve_left hc
  · intro hw
    obtain ⟨ha,hb,hc⟩ := transverse_zero hp w (congrArg (· ^ 2) hw)
    rw [hw,ha,hb] at h
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (w.val 0 : ZMod p) * (v.val 3 - (v.val 0 : ZMod p)) = 0 by
      linear_combination h)).resolve_left hc

theorem prime_chart (hp : p % 4 = 3) (v w : primitive 2)
    (h : (pairing v w : ZMod p) = 0) :
    ∃ s : ℤ, s ^ 2 = 1 ∧
      ((v.val 3 - s * v.val 0 : ℤ) : ZMod p) ≠ 0 ∧
      ((w.val 3 - s * w.val 0 : ℤ) : ZMod p) ≠ 0 := by
  have he := same_axis hp v w h
  by_cases hv : (v.val 3 : ZMod p) = v.val 0
  · have h2 : (2 : ZMod p) ≠ 0 := by
      change ((2 : ℕ) : ZMod p) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have plus (u : primitive 2) (hu : (u.val 3 : ZMod p) = u.val 0) :
        ((u.val 3 - (-1) * u.val 0 : ℤ) : ZMod p) ≠ 0 := by
      have hn := (transverse_zero hp u (congrArg (· ^ 2) hu)).2.2
      simpa [hu, two_mul] using mul_ne_zero h2 hn
    exact ⟨-1, by decide, plus v hv, plus w (he.mp hv)⟩
  · exact ⟨1, by decide, by simpa using sub_ne_zero.mpr hv,
      by simpa using sub_ne_zero.mpr (mt he.mpr hv)⟩

end SharpDistanceProfilesRationalPointsSpheres
