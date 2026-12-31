/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import SharpDistanceProfilesRationalPointsSpheres.PrimeCharts

/-!
# The odd factor of a positive pairing

Use a transverse norm identity separately at each prime congruent to
three modulo four. The argument applies to arbitrary congruence classes.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


/-- Clear the denominators of the two transverse coordinates. -/
theorem transverse_norm (v w : primitive 2) (s : ℤ) (hs : s^2 = 1) :
    let r := v.val 3 - s * v.val 0
    let t := w.val 3 - s * w.val 0
    (r * w.val 1 - t * v.val 1)^2 + (r * w.val 2 - t * v.val 2)^2 =
      2 * r * t * pairing v w := by
  dsimp only
  rw [pair_three]
  linear_combination
    -(v.val 3 - s * v.val 0)^2 * null_three w -
    (w.val 3 - s * w.val 0)^2 * null_three v +
    (v.val 0 * w.val 3 - w.val 0 * v.val 3)^2 * hs

/-- Transfer the valuation condition from a norm to the desired factor. -/
theorem valuation_transfer {p u : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    (hpu : p ∣ u) (hu : 0 < u) {m x y : ℤ} (hm : (m : ZMod p) ≠ 0)
    (he : x^2 + y^2 = m * (u : ℤ)) : Even (padicValNat p u) := by
  have hnd : ¬ p ∣ m.natAbs := by
    intro hd
    apply hm
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    simpa using (Int.natAbs_dvd_natAbs.mp (show (p : ℤ).natAbs ∣ m.natAbs by simpa using hd))
  have hm0 : m.natAbs ≠ 0 := fun hz => hnd (hz.symm ▸ dvd_zero p)
  have hrep : m.natAbs * u = x.natAbs^2 + y.natAbs^2 := by
    have h := congrArg Int.natAbs he.symm
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h
    rw [h]
    apply Int.natCast_inj.mp
    simp [abs_of_nonneg (show 0 ≤ x^2 + y^2 by positivity)]
  have hf : p ∈ (m.natAbs * u).primeFactors := Nat.mem_primeFactors.mpr
    ⟨Fact.out, dvd_mul_of_dvd_right hpu _, mul_ne_zero hm0 hu.ne'⟩
  have hh := Nat.eq_sq_add_sq_iff.mp ⟨_, _, hrep⟩ p hf hp
  rwa [padicValNat.mul hm0 hu.ne', padicValNat.eq_zero_of_not_dvd hnd, zero_add] at hh

theorem pairing_odd_part {A : Set (Fin (2+2) → ZMod N)} (v : primitive 2)
    {e u : ℕ} (hu : 0 < u) (hn : 2^e * u ∈ spectrum A v) :
    ∃ a b : ℤ, (u : ℤ) = a^2 + b^2 := by
  obtain ⟨_, w, _, hw⟩ := hn
  change pairing v w = ((2^e * u : ℕ) : ℤ) at hw
  suffices ∃ a b : ℕ, u = a^2 + b^2 by
    obtain ⟨a,b,h⟩ := this
    exact ⟨a,b,by exact_mod_cast h⟩
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hpu hp
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hpu⟩
  have hd := Nat.dvd_of_mem_primeFactors hpu
  have h0 : (pairing v w : ZMod p) = 0 := by
    rw [hw, Int.cast_natCast, ZMod.natCast_eq_zero_iff]
    exact dvd_mul_of_dvd_right hd _
  obtain ⟨s,hs,hr,ht⟩ := prime_chart hp v w h0
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have he := transverse_norm v w s hs
  dsimp only at he
  rw [hw, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc] at he
  refine valuation_transfer hp hd hu ?_ he
  rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hr) ht) (pow_ne_zero _ h2)

end SharpDistanceProfilesRationalPointsSpheres
