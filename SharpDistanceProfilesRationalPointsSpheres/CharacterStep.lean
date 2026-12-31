/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.GaussianShell
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import Mathlib.NumberTheory.Divisors

/-!
# Divisor sums of the character modulo four

Inclusion and exclusion on the divisors before and after multiplication
by a prime give the same recurrence as the Gaussian norm counts.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology
local notation "GZ" => GaussianInt

open ZMod

theorem prime_divisors_union {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    k.divisors ∪ k.divisors.image (p * ·) = (p*k).divisors := by
  ext n
  simp only [Finset.mem_union,Nat.mem_divisors,Finset.mem_image,
    hk.ne', (mul_pos hp.pos hk).ne',ne_eq,not_false_eq_true,and_true]
  constructor
  · rintro (h|⟨m,hm,rfl⟩)
    · exact dvd_mul_of_dvd_right h p
    exact mul_dvd_mul_left p hm
  rintro ⟨m,h⟩
  have H : p ∣ n*m := by rw [← h]; exact dvd_mul_right _ _
  rcases hp.dvd_mul.mp H with ⟨a,rfl⟩|⟨a,rfl⟩
  · rw [mul_assoc] at h
    exact Or.inr ⟨a,⟨m,mul_left_cancel₀ hp.ne_zero h⟩,rfl⟩
  rw [mul_left_comm] at h
  exact Or.inl ⟨a,mul_left_cancel₀ hp.ne_zero h⟩

theorem prime_divisors_inter {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    k.divisors ∩ k.divisors.image (p * ·) =
      (if p ∣ k then (k/p).divisors else ∅).image (p * ·) := by
  ext n
  rw [Finset.mem_inter,Finset.mem_image,Finset.mem_image]
  constructor
  · rintro ⟨h,m,_,rfl⟩
    have hd := (Nat.mem_divisors.mp h).1
    have e : p ∣ k := (dvd_mul_right p m).trans hd
    have he := Nat.mul_div_cancel' e
    refine ⟨m,?_,rfl⟩
    simp only [e,ite_true,Nat.mem_divisors]
    refine ⟨?_,(Nat.div_pos (Nat.le_of_dvd hk e) hp.pos).ne'⟩
    exact (mul_dvd_mul_iff_left hp.ne_zero).mp (by rw [he]; exact hd)
  rintro ⟨m,hm,rfl⟩
  split at hm
  · rename_i h
    have hd : p*m ∣ k := (mul_dvd_mul_left p (Nat.mem_divisors.mp hm).1).trans
      (dvd_of_eq (Nat.mul_div_cancel' h))
    exact ⟨Nat.mem_divisors.mpr ⟨hd,hk.ne'⟩,m,Nat.mem_divisors.mpr
      ⟨(dvd_mul_left m p).trans hd,hk.ne'⟩,rfl⟩
  simp at hm

theorem character_step {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (∑ m ∈ (p*k).divisors, (χ₄ m : ℝ)) + (χ₄ p : ℝ) *
    (if p ∣ k then ∑ m ∈ (k/p).divisors, (χ₄ m : ℝ) else 0) =
    (∑ m ∈ k.divisors, (χ₄ m : ℝ)) + (χ₄ p : ℝ) * ∑ m ∈ k.divisors, (χ₄ m : ℝ) := by
  have e (s : Finset ℕ) : (∑ m ∈ s.image (p * ·), (χ₄ m : ℝ)) =
      (χ₄ p : ℝ) * ∑ m ∈ s, (χ₄ m : ℝ) := by
    rw [Finset.sum_image (mul_right_injective₀ hp.ne_zero).injOn,Finset.mul_sum]
    simp [map_mul]
  have H : (∑ m ∈ k.divisors ∪ k.divisors.image (p * ·), (χ₄ m : ℝ)) +
      (∑ m ∈ k.divisors ∩ k.divisors.image (p * ·), (χ₄ m : ℝ)) =
      (∑ m ∈ k.divisors, (χ₄ m : ℝ)) + ∑ m ∈ k.divisors.image (p * ·), (χ₄ m : ℝ) :=
    Finset.sum_union_inter
  rw [prime_divisors_union hp hk,prime_divisors_inter hp hk,e,e] at H
  split <;> rename_i h <;> simpa [h] using H

end SharpDistanceProfilesRationalPointsSpheres
