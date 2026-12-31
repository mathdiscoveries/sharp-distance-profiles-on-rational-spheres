/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Binary
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Integral Hopf coordinates

The Hermitian matrix of a coprime pair has entries generating the unit
ideal. Passing to three spatial coordinates and a height costs at most
a factor of two in the common divisor.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology
local notation "GZ" => GaussianInt

/-- A Gaussian pair in the order horizontal real and imaginary parts,
axial difference of norms, and total norm. -/
def hopf (p q : GZ) : Fin 4 → ℤ :=
  ![2 * (p * star q).re, 2 * (p * star q).im, p.norm - q.norm, p.norm + q.norm]

theorem hopf_scale (a p q : GZ) (i : Fin 4) :
    hopf (a*p) (a*q) i = a.norm * hopf p q i := by
  fin_cases i <;> simp [hopf,Zsqrtd.norm_def] <;> ring

theorem hopf_null (p q : GZ) :
    hopf p q 3 ^ 2 = ∑ i : Fin 3, hopf p q i.castSucc ^ 2 := by
  simp [Fin.sum_univ_succ,hopf,Zsqrtd.norm_def]
  ring

theorem hopf_pos {p q : GZ} (h : p ≠ 0 ∨ q ≠ 0) : 0 < hopf p q 3 := by
  change 0 < p.norm + q.norm
  rcases h with h|h
  · exact add_pos_of_pos_of_nonneg (GaussianInt.norm_pos.mpr h) (GaussianInt.norm_nonneg q)
  · exact add_pos_of_nonneg_of_pos (GaussianInt.norm_nonneg p) (GaussianInt.norm_pos.mpr h)

theorem gaussian_reduce {p q : GZ} (h : p ≠ 0 ∨ q ≠ 0) :
    ∃ a x y : GZ, a ≠ 0 ∧ IsCoprime x y ∧ p = a*x ∧ q = a*y := by
  let g := EuclideanDomain.gcd p q
  obtain ⟨x,hx⟩ := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨y,hy⟩ := EuclideanDomain.gcd_dvd_right p q
  change p = g*x at hx
  change q = g*y at hy
  have hn : g ≠ 0 := by
    intro e
    simp [hx,hy,e] at h
  refine ⟨g,x,y,hn,⟨EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q,?_⟩,hx,hy⟩
  apply mul_left_cancel₀ hn
  rw [mul_one]
  calc
    _ = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q := by
      conv_rhs => lhs; lhs; rw [hx]
      conv_rhs => rhs; lhs; rw [hy]
      ring
    _ = g := (EuclideanDomain.gcd_eq_gcd_ab p q).symm

theorem hopf_divisor {p q : GZ} (h : IsCoprime p q) {n : ℤ}
    (hn : ∀ i, n ∣ hopf p q i) : n ∣ 2 := by
  have hp : n ∣ 2*p.norm := by
    convert dvd_add (hn 3) (hn 2) using 1
    simp [hopf]; ring
  have hq : n ∣ 2*q.norm := by
    convert dvd_sub (hn 3) (hn 2) using 1
    simp [hopf]; ring
  have h₁ : (n : GZ) ∣ 2 * p * star p := by
    rw [mul_assoc,← Zsqrtd.norm_eq_mul_conj]
    simpa using (map_dvd (Int.castRingHom GZ) hp)
  have h₂ : (n : GZ) ∣ 2 * q * star q := by
    rw [mul_assoc,← Zsqrtd.norm_eq_mul_conj]
    simpa using (map_dvd (Int.castRingHom GZ) hq)
  have h₃ : (n : GZ) ∣ 2 * p * star q := by
    obtain ⟨a,ha⟩ := hn 0
    obtain ⟨b,hb⟩ := hn 1
    change 2 * (p * star q).re = n * a at ha
    change 2 * (p * star q).im = n * b at hb
    refine ⟨⟨a,b⟩,?_⟩
    rw [mul_assoc,two_mul]
    ext <;> simp at ha hb ⊢ <;> omega
  have h₄ : (n : GZ) ∣ 2 * q * star p := by
    obtain ⟨a,ha⟩ := h₃
    refine ⟨star a,?_⟩
    have he := congrArg star ha
    simp only [star_mul, star_star,star_ofNat,star_intCast] at he
    linear_combination he
  obtain ⟨a,b,hab⟩ := h
  have hh : (n : GZ) ∣ 2 := by
    convert dvd_add (dvd_add (h₁.mul_right (a*star a)) (h₂.mul_right (b*star b)))
      (dvd_add (h₃.mul_right (a*star b)) (h₄.mul_right (b*star a))) using 1
    calc
      (2 : GZ) = 2 * (a*p+b*q) * star (a*p+b*q) := by rw [hab]; simp
      _ = _ := by rw [star_add, star_mul,star_mul]; ring
  obtain ⟨r,hr⟩ := hh
  refine ⟨r.re,?_⟩
  simpa using congrArg Zsqrtd.re hr

end SharpDistanceProfilesRationalPointsSpheres
