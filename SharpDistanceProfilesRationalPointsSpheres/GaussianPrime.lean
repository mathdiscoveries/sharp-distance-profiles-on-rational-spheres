/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.GaussianShell

/-!
# Splitting and conjugate factors of Gaussian norms

For primes congruent to one modulo four the two conjugate factors
are separated using the trace of a sum-of-squares representation.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology
local notation "GZ" => GaussianInt


theorem norm_prime {p : ℕ} (hp : p.Prime) {a : GZ} (ha : a.norm = p) : Prime a := by
  rw [← irreducible_iff_prime]
  constructor
  · rw [← Zsqrtd.norm_eq_one_iff,ha,Int.natAbs_natCast]
    exact hp.ne_one
  intro x y h
  rw [h,Zsqrtd.norm_mul] at ha
  have he : x.norm.natAbs * y.norm.natAbs = p := by
    rw [← Int.natAbs_mul,ha,Int.natAbs_natCast]
  rw [← Zsqrtd.norm_eq_one_iff,← Zsqrtd.norm_eq_one_iff]
  simpa using hp.prime.irreducible.isUnit_or_isUnit he.symm

theorem conjugate_choice {p k : ℕ} (hp : p.Prime) {a z : GZ}
    (ha : a.norm = p) (hz : z ∈ normShell (p*k)) : a ∣ z ∨ star a ∣ z := by
  have hd : a ∣ z * star z := by
    rw [← Zsqrtd.norm_eq_mul_conj,mem_normShell.mp hz,Nat.cast_mul,← ha,
      Int.cast_mul,Zsqrtd.norm_eq_mul_conj,mul_assoc]
    exact dvd_mul_right _ _
  rcases (norm_prime hp ha).dvd_or_dvd hd with h|⟨w,hw⟩
  · exact Or.inl h
  exact Or.inr ⟨star w,by rw [← star_mul',← hw,star_star]⟩

theorem split_factor {p : ℕ} (hp : p.Prime) (h : p%4 = 1) :
    ∃ a : GZ, a.norm = p ∧ ¬ a ∣ star a := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,he⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  let a : GZ := ⟨x,y⟩
  have ha : a.norm = p := by
    simp [a,Zsqrtd.norm_def,← he,sq]
  refine ⟨a,ha,?_⟩
  intro hd
  have ht : a ∣ ((2*x : ℕ) : GZ) := by
    convert dvd_add (dvd_refl a) hd using 1
    simp [a,Zsqrtd.ext_iff,two_mul]
  obtain ⟨w,hw⟩ := ht
  have hw' := congrArg (@Zsqrtd.norm (-1)) hw
  rw [Zsqrtd.norm_natCast,Zsqrtd.norm_mul,ha] at hw'
  have H : p ∣ (2*x)*(2*x) := by
    exact_mod_cast (show (p:ℤ) ∣ ((2*x:ℕ):ℤ) * ((2*x:ℕ):ℤ) from ⟨_,hw'⟩)
  have h₂ := hp.two_le
  have hx : p ∣ x := (hp.dvd_mul.mp ((hp.dvd_mul.mp H).elim id id)).resolve_left
    (fun e => by have := Nat.le_of_dvd (by decide : 0 < 2) e; omega)
  have hy : p ∣ y := hp.dvd_of_dvd_pow (show p ∣ y^2 by
    rw [← Nat.dvd_add_right (dvd_pow hx (by decide : 2 ≠ 0)),he])
  have e : p^2 ∣ p := by
    nth_rw 2 [← he]
    exact dvd_add (pow_dvd_pow_of_dvd hx 2) (pow_dvd_pow_of_dvd hy 2)
  nlinarith [Nat.le_of_dvd hp.pos e]

end SharpDistanceProfilesRationalPointsSpheres
