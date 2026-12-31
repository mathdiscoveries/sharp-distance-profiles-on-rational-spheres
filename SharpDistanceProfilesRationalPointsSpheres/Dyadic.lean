/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.OddPart
public import Mathlib.RingTheory.Int.Basic

/-!
# Dyadic divisibility of the cross-multiplied coordinate differences

Extract a common power of two from a sum of three squares, then use the
pairing to distinguish the coordinate on the odd leg.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


theorem three_squares_divide (r : ℕ) (x y z b : ℤ)
    (h : x^2 + y^2 + z^2 = ((2:ℤ)^r)^2 * b) :
    ∃ X Y Z : ℤ, x = 2^r * X ∧ y = 2^r * Y ∧ z = 2^r * Z ∧ X^2 + Y^2 + Z^2 = b := by
  induction r generalizing x y z with
  | zero => exact ⟨x,y,z,by simp,by simp,by simp,by simpa using h⟩
  | succ r ih =>
    rw [pow_succ (2:ℤ) r, mul_pow] at h
    have hd : (4 : ℤ) ∣ x^2 + y^2 + z^2 := by
      rw [h]
      exact ⟨((2:ℤ)^r)^2 * b,by ring⟩
    have h1 := Int.sq_emod_four x
    have h2 := Int.sq_emod_four y
    have h3 := Int.sq_emod_four z
    obtain ⟨a,ha⟩ : (2:ℤ) ∣ x := by omega
    obtain ⟨c,hc⟩ : (2:ℤ) ∣ y := by omega
    obtain ⟨d,hd'⟩ : (2:ℤ) ∣ z := by omega
    rw [ha,hc,hd'] at h
    obtain ⟨X,Y,Z,hx,hy,hz,he⟩ := ih a c d (by apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide); linear_combination h)
    exact ⟨X,Y,Z,by rw [ha,hx,pow_succ]; ring,by rw [hc,hy,pow_succ]; ring,
      by rw [hd',hz,pow_succ]; ring,he⟩

theorem third_index (i k : Fin 3) (hik : i ≠ k) :
    ∃ l : Fin 3, ∀ f : Fin 3 → ℤ, ∑ t, f t = f i + f k + f l := by
  fin_cases i <;> fin_cases k <;> first
    | exact (hik rfl).elim
    | exact ⟨0, by intro f; simp [Fin.sum_univ_succ]; ring1⟩
    | exact ⟨1, by intro f; simp [Fin.sum_univ_succ]; ring1⟩
    | exact ⟨2, by intro f; simp [Fin.sum_univ_succ]; ring1⟩

/-- Obtain the norm and dot product constraints without changing the order of the even legs. -/
theorem deviation_identities (v w : primitive 2) (i k l : Fin 3)
    (hs : ∀ f : Fin 3 → ℤ, ∑ t, f t = f i + f k + f l) :
    let f := fun t : Fin 3 => v.val 3 * w.val t.castSucc - w.val 3 * v.val t.castSucc
    (f i)^2 + (f k)^2 + (f l)^2 = 2 * v.val 3 * w.val 3 * pairing v w ∧
    v.val i.castSucc * f i + v.val k.castSucc * f k + v.val l.castSucc * f l =
      -(v.val 3) * pairing v w := by
  have hn (u : primitive 2) : u.val 3 ^ 2 = u.val i.castSucc ^ 2 +
      u.val k.castSucc ^ 2 + u.val l.castSucc ^ 2 :=
    u.property.2.1.trans (hs (fun t => u.val t.castSucc ^ 2))
  have hp : pairing v w = v.val 3 * w.val 3 -
      (v.val i.castSucc * w.val i.castSucc + v.val k.castSucc * w.val k.castSucc +
      v.val l.castSucc * w.val l.castSucc) := by
    unfold pairing
    rw [hs]
    rfl
  dsimp only
  rw [hp]
  constructor
  · linear_combination -(w.val 3)^2 * hn v - (v.val 3)^2 * hn w
  · linear_combination w.val 3 * hn v

theorem deviation_parity (v w : primitive 2) (i k : Fin 3)
    (hik : i ≠ k) (hi : Even (v.val i.castSucc)) (hk : Even (v.val k.castSucc))
    (r : ℕ) (b : ℤ) (he : 2 * pairing v w = ((2:ℤ)^r)^2 * b) (hr : 2 ≤ r) :
    ∃ X Y Z : ℤ,
      v.val 3 * w.val i.castSucc - w.val 3 * v.val i.castSucc = 2^r * X ∧
      v.val 3 * w.val k.castSucc - w.val 3 * v.val k.castSucc = 2^r * Y ∧
      Even Z ∧ X^2 + Y^2 + Z^2 = v.val 3 * w.val 3 * b := by
  obtain ⟨l,hs⟩ := third_index i k hik
  have ho := (leg_parity v).1
  have hl : Odd (v.val l.castSucc) := by
    have hn : v.val 3 ^ 2 = v.val i.castSucc ^ 2 +
        v.val k.castSucc ^ 2 + v.val l.castSucc ^ 2 :=
      v.property.2.1.trans (hs (fun t => v.val t.castSucc ^ 2))
    have hh := Int.sq_emod_four (v.val 3)
    have ha := Int.sq_emod_four (v.val i.castSucc)
    have hb := Int.sq_emod_four (v.val k.castSucc)
    have hc := Int.sq_emod_four (v.val l.castSucc)
    rw [Int.even_iff] at hi hk
    rw [Int.odd_iff] at ho ⊢
    omega
  obtain ⟨h1,h2⟩ := deviation_identities v w i k l hs
  rw [show 2 * v.val 3 * w.val 3 * pairing v w =
      ((2:ℤ)^r)^2 * (v.val 3 * w.val 3 * b) by linear_combination v.val 3 * w.val 3 * he] at h1
  obtain ⟨X,Y,Z,hx,hy,hz,hn⟩ := three_squares_divide r _ _ _ _ h1
  refine ⟨X,Y,Z,hx,hy,?_,hn⟩
  rw [hx,hy,hz] at h2
  have hd : (2:ℤ)^(r+1) ∣ pairing v w := by
    apply (mul_dvd_mul_iff_left (show (2:ℤ) ≠ 0 by decide)).mp
    rw [he, ← pow_mul, ← pow_succ']
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  obtain ⟨a,ha⟩ := hd
  rw [ha, pow_succ] at h2
  have h3 : v.val i.castSucc * X + v.val k.castSucc * Y + v.val l.castSucc * Z =
      -(v.val 3) * 2 * a := by
    apply mul_left_cancel₀ (show (2:ℤ)^r ≠ 0 by positivity)
    linear_combination h2
  rw [← Int.not_even_iff_odd] at hl
  by_contra hz'
  have hodd := (Int.not_even_iff_odd.mp hl).mul (Int.not_even_iff_odd.mp hz')
  have hev : Even (v.val i.castSucc * X + v.val k.castSucc * Y + v.val l.castSucc * Z) := by
    rw [h3]
    exact ((even_two.mul_left _).mul_right _)
  exact (Int.not_even_iff_odd.mpr hodd) (by simpa using hev.sub ((hi.mul_right X).add (hk.mul_right Y)))

end SharpDistanceProfilesRationalPointsSpheres
