/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Tactic.LinearCombination
public import SharpDistanceProfilesRationalPointsSpheres.Cone

/-!
# Integral translations fixing a signed coordinate pole

The transformation in two spatial coordinates acts by adding twice an
integer multiple of the null coordinate to the transverse coordinate.
Parameters divisible by the level preserve allowance. For an allowed input
off the fixed ray, a nonzero such parameter gives a different allowed vector.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres

variable {d N : ℕ}

local notation "I" => Fin (d+1)

theorem vanishing_coord (v : primitive d) {i j : I} (hne : i ≠ j)
    (h : v.val i.castSucc ^ 2 = v.val (Fin.last (d+1)) ^ 2) : v.val j.castSucc = 0 := by
  have hle : v.val i.castSucc ^ 2 + v.val j.castSucc ^ 2 ≤ v.val (Fin.last (d+1)) ^ 2 := by
    rw [v.property.2.1]
    have ht := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun k : I => v.val k.castSucc ^ 2) (Finset.subset_univ ({i,j} : Finset I))
      (fun _ _ _ => sq_nonneg _)
    simpa [hne] using ht
  nlinarith [sq_nonneg (v.val j.castSucc)]

/-- One of the first three signed poles avoids both directions. -/
theorem common_pole (hd : 1 ≤ d) (v w : primitive d) :
    ∃ i j : I, ∃ s : ℤ, i ≠ j ∧ s^2 = 1 ∧
      0 < v.val (Fin.last (d+1)) - s * v.val i.castSucc ∧ 0 < w.val (Fin.last (d+1)) - s * w.val i.castSucc := by
  let i : I := 0
  let j : I := ⟨1, by omega⟩
  have hij : i ≠ j := by intro he; have := congrArg Fin.val he; simp [i,j] at this
  have hv := abs_le.mp (coord_bound v i)
  have hw := abs_le.mp (coord_bound w i)
  have hv' := v.property.1
  have hw' := w.property.1
  by_cases hp : v.val i.castSucc < v.val (Fin.last (d+1)) ∧ w.val i.castSucc < w.val (Fin.last (d+1))
  · exact ⟨i,j,1,hij,by norm_num,by linarith [hp.1],by linarith [hp.2]⟩
  by_cases hm : - v.val (Fin.last (d+1)) < v.val i.castSucc ∧ - w.val (Fin.last (d+1)) < w.val i.castSucc
  · exact ⟨i,j,-1,hij,by norm_num,by linarith [hm.1],by linarith [hm.2]⟩
  have h₁ : v.val i.castSucc = v.val (Fin.last (d+1)) ∨ v.val i.castSucc = - v.val (Fin.last (d+1)) := by omega
  have h₂ : w.val i.castSucc = w.val (Fin.last (d+1)) ∨ w.val i.castSucc = - w.val (Fin.last (d+1)) := by omega
  have ez := vanishing_coord v hij (by rcases h₁ with e|e <;> simp [e])
  have ew := vanishing_coord w hij (by rcases h₂ with e|e <;> simp [e])
  exact ⟨j,i,1,hij.symm,by norm_num,by rw [ez]; simpa,by rw [ew]; simpa⟩

/-- Spatial updates in two selected coordinates. -/
def moved (w : primitive d) (i j : I) (a b : ℤ) (k : I) : ℤ :=
  w.val k.castSucc + (if k = i then a else 0) + (if k = j then b else 0)

theorem moved_sq (w : primitive d) {i j : I} (hne : i ≠ j) (a b : ℤ) :
    ∑ k, moved w i j a b k ^ 2 =
      w.val (Fin.last (d+1)) ^ 2 + (2 * w.val i.castSucc * a + a^2) + (2 * w.val j.castSucc * b + b^2) := by
  have e (k : I) : moved w i j a b k ^ 2 = w.val k.castSucc ^ 2 +
      (if k = i then 2 * w.val i.castSucc * a + a^2 else 0) +
      (if k = j then 2 * w.val j.castSucc * b + b^2 else 0) := by
    by_cases hi : k = i
    · simp [hi, moved, hne]; ring
    by_cases hj : k = j
    · simp [hj, moved, hne.symm]; ring
    simp [moved, hi, hj]
  simp only [e, Finset.sum_add_distrib]
  rw [← w.property.2.1]
  simp

theorem moved_dot (v w : primitive d) (i j : I) (a b : ℤ) :
    ∑ k : I, v.val k.castSucc * moved w i j a b k =
      (∑ k : I, v.val k.castSucc * w.val k.castSucc) + v.val i.castSucc * a + v.val j.castSucc * b := by
  simp [moved, mul_add, mul_ite, Finset.sum_add_distrib]

/-- Canceling the longitudinal update recovers the original null coordinate. -/
theorem shear_primitive (w : primitive d) {i j : I} (hne : i ≠ j)
    {s : ℤ} (hs : s^2 = 1) (hw : 0 < w.val (Fin.last (d+1)) - s * w.val i.castSucc) (m : ℤ) :
    let r := w.val (Fin.last (d+1)) - s * w.val i.castSucc
    let z := 2*m*w.val j.castSucc + 2*m^2*r
    Fin.snoc (α := fun _ => ℤ) (moved w i j (s*z) (2*m*r)) (w.val (Fin.last (d+1)) + z) ∈ primitive d := by
  intro r z
  have hx : moved w i j (s*z) (2*m*r) i = w.val i.castSucc + s*z := by simp [moved,hne]
  have hy : moved w i j (s*z) (2*m*r) j = w.val j.castSucc + 2*m*r := by simp [moved,hne.symm]
  have hr : w.val (Fin.last (d+1)) + z - s*(w.val i.castSucc + s*z) = r := by
    dsimp [r]
    linear_combination -z * hs
  have hq : (w.val (Fin.last (d+1)) + z)^2 = ∑ k, moved w i j (s*z) (2*m*r) k ^ 2 := by
    rw [moved_sq w hne, mul_pow s z, hs]
    dsimp [z,r]
    ring
  simp only [primitive, Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc]
  refine ⟨?_,hq,?_⟩
  · have hle : (s * (w.val i.castSucc + s*z))^2 ≤ (w.val (Fin.last (d+1)) + z)^2 := by
      rw [mul_pow,hs,one_mul,hq,← hx]
      exact Finset.single_le_sum (f := fun k => moved w i j (s*z) (2*m*r) k ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    have hlt : s*(w.val i.castSucc + s*z) < w.val (Fin.last (d+1)) + z := by linarith
    nlinarith
  · intro n hn
    have hh := hn (Fin.last (d+1))
    have hi := hn i.castSucc
    have hj := hn j.castSucc
    rw [Fin.snoc_last] at hh
    rw [Fin.snoc_castSucc, hx] at hi
    rw [Fin.snoc_castSucc, hy] at hj
    have dr : (n : ℤ) ∣ r := hr ▸ dvd_sub hh (dvd_mul_of_dvd_right hi s)
    have dy : (n : ℤ) ∣ w.val j.castSucc :=
      (dvd_add_left (dvd_mul_of_dvd_right dr (2*m))).mp hj
    have dz : (n : ℤ) ∣ z :=
      dvd_add (dvd_mul_of_dvd_right dy _) (dvd_mul_of_dvd_right dr _)
    apply w.property.2.2
    intro k
    refine Fin.lastCases ((dvd_add_left dz).mp hh) (fun l => ?_) k
    have hl := hn l.castSucc
    rw [Fin.snoc_castSucc,moved] at hl
    have d₁ : (n : ℤ) ∣ if l = i then s*z else 0 := by
      split
      · exact dvd_mul_of_dvd_right dz _
      · exact dvd_zero _
    have d₂ : (n : ℤ) ∣ if l = j then 2*m*r else 0 := by
      split
      · exact dvd_mul_of_dvd_right dr _
      · exact dvd_zero _
    exact (dvd_add_left d₁).mp ((dvd_add_left d₂).mp hl)

end SharpDistanceProfilesRationalPointsSpheres
