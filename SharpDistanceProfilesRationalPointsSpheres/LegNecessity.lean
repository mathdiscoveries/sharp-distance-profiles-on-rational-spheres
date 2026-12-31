/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Dyadic
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Necessity in the pairing table

The parity of each normalized difference determines which residue would
force a forbidden zero. The sum of their squares selects the applicable row.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


theorem forbidden_residues {j : ℕ} (hj : 3 ≤ j) {v w : primitive 2}
    (hw : allowed (legClasses j) w) (i : Fin 3) {X : ℤ}
    (hx : v.val 3 * w.val i.castSucc - w.val 3 * v.val i.castSucc = 2^(j-1) * X) :
    ((v.val i.castSucc : ZMod (2^j)) = 0 → Odd X) ∧
    ((v.val i.castSucc : ZMod (2^j)) = 2^(j-1) → Even X) := by
  have hn : ¬(2:ℤ)^j ∣ v.val 3 * w.val i.castSucc :=
    fun hd => legs_allowed.mp hw i
      ((Int.isCoprime_two_left.mpr (leg_parity v).1).pow_left.dvd_of_dvd_mul_left hd)
  have hpow : (2:ℤ)^j = 2^(j-1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  constructor
  · intro ha
    have hd : (2:ℤ)^j ∣ v.val i.castSucc := by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
    rw [← Int.not_even_iff_odd]
    rintro ⟨x,hx'⟩
    apply hn
    obtain ⟨y,hy⟩ := hd
    refine ⟨x + w.val 3 * y, ?_⟩
    rw [hy,hx',hpow] at hx
    rw [hpow]
    linear_combination hx
  · intro ha
    have hd : (2:ℤ)^j ∣ v.val i.castSucc - (2:ℤ)^(j-1) := by
      have h0 : ((v.val i.castSucc - (2:ℤ)^(j-1) : ℤ) : ZMod (2^j)) = 0 := by
        push_cast
        exact sub_eq_zero.mpr ha
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    by_contra hh
    obtain ⟨x,hx'⟩ := Int.not_even_iff_odd.mp hh
    obtain ⟨y,hy⟩ := hd
    obtain ⟨z,hz⟩ := (leg_parity w).1
    apply hn
    refine ⟨x + z + 1 + w.val 3 * y, ?_⟩
    rw [sub_eq_iff_eq_add.mp hy,hx',hz,hpow] at hx
    rw [hpow,hz]
    linear_combination hx

/-- Read the three nontrivial rows from the normalized norm modulo four. -/
theorem normalized_rows {j e : ℕ} (hj : 3 ≤ j) (he : 2*j-3 ≤ e)
    {X Y Z u : ℤ} (hu : Odd u) (hz : Even Z)
    (hn : X^2 + Y^2 + Z^2 = 2^(e-(2*j-3)) * u)
    (a b : ZMod (2^j))
    (hi : (a = 0 → Odd X) ∧ (a = 2^(j-1) → Even X))
    (hk : (b = 0 → Odd Y) ∧ (b = 2^(j-1) → Even Y)) : legTest j e a b := by
  have h1 := Int.sq_emod_four X
  have h2 := Int.sq_emod_four Y
  have h3 := Int.sq_emod_four Z
  simp only [Int.even_iff, Int.odd_iff] at hi hk hz hu
  simp only [legTest, ite_eq_right (show ¬e ≤ 2*j-4 by omega)]
  split
  · rw [show e-(2*j-3) = 0 by omega, pow_zero, one_mul] at hn
    rintro (⟨ha,hb⟩ | ⟨ha,hb⟩)
    · have := hi.1 ha
      have := hk.1 hb
      omega
    · have := hi.2 ha
      have := hk.2 hb
      omega
  split
  · rw [show e-(2*j-3) = 1 by omega, pow_one] at hn
    constructor
    · intro ha
      have := hi.2 ha
      omega
    · intro hb
      have := hk.2 hb
      omega
  have hd : 4 ∣ X^2 + Y^2 + Z^2 := by
    rw [hn]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (2:ℤ) (show 2 ≤ e-(2*j-3) by omega)) _
  constructor
  · intro ha
    have := hi.1 ha
    omega
  · intro hb
    have := hk.1 hb
    omega

theorem necessary_leg_test (j : ℕ) (hj : 3 ≤ j) (v : primitive 2) (i k : Fin 3)
    (hik : i ≠ k) (hi : Even (v.val i.castSucc)) (hk : Even (v.val k.castSucc))
    {e u : ℕ} (hu : Odd u) (hn : 2^e * u ∈ spectrum (legClasses j) v) :
    legTest j e (v.val i.castSucc) (v.val k.castSucc) := by
  by_cases h : e ≤ 2*j-4
  · simp [legTest,h]
  obtain ⟨_,w,hw,hp⟩ := hn
  change pairing v w = ((2^e * u : ℕ) : ℤ) at hp
  have he : 2 * pairing v w = ((2:ℤ)^(j-1))^2 * (2^(e-(2*j-3)) * (u:ℤ)) := by
    rw [hp,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,← pow_succ',
      ← pow_mul,← mul_assoc,← pow_add,show (j-1)*2+(e-(2*j-3)) = e+1 by omega]
  obtain ⟨X,Y,Z,hx,hy,hz,hn⟩ := deviation_parity v w i k hik hi hk _ _ he (by omega)
  have ho : Odd (u:ℤ) := by exact_mod_cast hu
  apply normalized_rows hj (by omega) (((leg_parity v).1.mul (leg_parity w).1).mul ho) hz
    _ _ _ (forbidden_residues hj hw i hx) (forbidden_residues hj hw k hy)
  linear_combination hn

theorem pairing_necessity (j : ℕ) (hj : 3 ≤ j) (v : primitive 2) (i k : Fin 3)
    (hik : i ≠ k) (hi : Even (v.val i.castSucc)) (hk : Even (v.val k.castSucc))
    {e u : ℕ} (hpos : 0 < u) (hu : Odd u) (hn : 2^e * u ∈ spectrum (legClasses j) v) :
    (∃ a b : ℤ, (u : ℤ) = a^2 + b^2) ∧ legTest j e (v.val i.castSucc) (v.val k.castSucc) :=
  ⟨pairing_odd_part v hpos hn, necessary_leg_test j hj v i k hik hi hk hu hn⟩

end SharpDistanceProfilesRationalPointsSpheres
