/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.BinaryIntegral
public import SharpDistanceProfilesRationalPointsSpheres.FiniteOrbits
public import SharpDistanceProfilesRationalPointsSpheres.Catalan

/-!
# Tail coefficients for binary leg restrictions

Evaluate the integral in every orbit on the plateau. This leaves a total
density and the density of the orbits with allowed representatives.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}



theorem binary_sums {j : ℕ} (hj : 3 ≤ j) {α : ℝ} (hα : α ∈ Icc (0:ℝ) (1/2)) :
    fixedK (legClasses j) α =
      (∑' i : ↥(range (orbit (d := 2) (2^j))), density i.val) / 3 -
      (if α = 0 then (∑' i : ↥(range (orbit (d := 2) (2^j))),
        if allowed (legClasses j) i.property.choose then density i.val else 0) else 0) / 6 := by
  have hN : 1 ≤ 2^j := one_le_pow₀ (by decide)
  let : Fintype (↥(range (orbit (d := 2) (2^j)))) := (finite_orbits 2 hN).fintype
  unfold fixedK tailK
  simp only [tsum_fintype,Nat.cast_ofNat]
  by_cases he : α = 0
  · rw [ite_eq_left he,ite_eq_left he]
    subst α
    rw [Finset.sum_div,Finset.sum_div,← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hi := fixed_orbit_integral (by decide : 1 ≤ 2) hN (binary_nonempty j hj)
      i.property.choose (show (0:ℝ) ∈ Ico (0:ℝ) 1 by simp)
    norm_num [binary_moment hj _ hα] at hi
    rw [hi]
    split <;> ring
  · rw [ite_eq_right he,ite_eq_right he,zero_div,sub_zero,Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hi := fixed_orbit_integral (by decide : 1 ≤ 2) hN (binary_nonempty j hj)
      i.property.choose (show α ∈ Ico (0:ℝ) 1 from ⟨hα.1,by linarith [hα.2]⟩)
    norm_num [he,binary_moment hj _ hα] at hi
    rw [hi]
    ring

theorem binary_coefficients {j : ℕ} (hj : 3 ≤ j)
    (ht : (∑' i : ↥(range (orbit (d := 2) (2^j))), density i.val) = 3 / (2 * ∑' l, catalanTerm l))
    (ha : (∑' i : ↥(range (orbit (d := 2) (2^j))), if allowed (legClasses j) i.property.choose then density i.val else 0) =
      let q : ℝ := 2^(j-2)
      (3 / (2 * ∑' l, catalanTerm l)) * (1 - 1/q + 1/(2*q^2))) :
    let G := ∑' l, catalanTerm l
    let q : ℝ := 2^(j-2)
    fixedK (legClasses j) 0 = (1 + 1/q - 1/(2*q^2))/(4*G) ∧
    (∀ α ∈ Ioc (0:ℝ) (1/2), fixedK (legClasses j) α = 1/(2*G)) ∧
    (j = 3 → fixedK (legClasses 3) 0 = 11 / (32*G)) := by
  dsimp only at ha ⊢
  have hz := binary_sums hj (show (0:ℝ) ∈ Icc (0:ℝ) (1/2) by norm_num)
  rw [ht,ite_eq_left rfl,ha] at hz
  refine ⟨hz.trans (by ring),?_,?_⟩
  · intro α hα
    rw [binary_sums hj ⟨hα.1.le,hα.2⟩,ht,ite_eq_right hα.1.ne']
    ring
  rintro rfl
  rw [hz]
  norm_num
  ring

end SharpDistanceProfilesRationalPointsSpheres
