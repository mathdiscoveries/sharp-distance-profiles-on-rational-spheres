/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Definitions
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Integral cone and chord distance

The null equation bounds all coordinates by the height, giving finite height
sections. The squared chord distance is twice the integral pairing divided
by the product of the heights.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres

open Set MeasureTheory
open scoped ENNReal
variable {d N : ℕ}


/-- Integral pairing before restriction to positive values. -/
def pairing (v w : primitive d) : ℤ :=
  v.val (Fin.last (d+1)) * w.val (Fin.last (d+1)) - ∑ i : Fin (d+1), v.val i.castSucc * w.val i.castSucc

theorem ht_pos (v : primitive d) : 0 < height v := by
  unfold height
  exact_mod_cast (show (0 : ℤ) < v.val (Fin.last (d+1)) from v.property.1)

theorem ht_one (v : primitive d) : 1 ≤ height v := by
  have h : 1 ≤ v.val (Fin.last (d+1)) := v.property.1
  unfold height
  exact_mod_cast h

theorem coord_bound (v : primitive d) (i : Fin (d+1)) :
    |v.val i.castSucc| ≤ v.val (Fin.last (d+1)) := by
  have h : v.val i.castSucc ^ 2 ≤ v.val (Fin.last (d+1)) ^ 2 := by
    rw [v.property.2.1]
    exact Finset.single_le_sum (f := fun j : Fin (d+1) => v.val j.castSucc ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← sq_le_sq₀ (abs_nonneg _) v.property.1.le, sq_abs]
  exact h

/-- In particular, the cardinalities in the definition of density count finite sets. -/
theorem finite_section (X : ℝ) : {v : primitive d | height v ≤ X}.Finite := by
  obtain ⟨m, hm⟩ := exists_int_gt X
  have hf : {f : Fin (d+2) → ℤ | ∀ i, f i ∈ Icc (-m) m}.Finite :=
    Set.Finite.pi' (t := fun _ => Icc (-m) m) (fun _ => finite_Icc _ _)
  refine Set.Finite.of_injOn (f := Subtype.val) ?_ Subtype.val_injective.injOn hf
  intro v hv i
  have h : v.val (Fin.last (d+1)) ≤ m := by
    have h' : height v ≤ (m : ℝ) := le_trans hv hm.le
    unfold height at h'
    exact_mod_cast h'
  apply abs_le.mp
  refine le_trans ?_ h
  refine Fin.lastCases ?_ (fun j => coord_bound v j) i
  exact le_of_eq (abs_of_pos v.property.1)

theorem direction_sphere (v : primitive d) :
    direction v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 := by
  rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one]
  have h : ∑ i : Fin (d+1), (v.val i.castSucc : ℝ)^2 = height v ^ 2 := by
    unfold height
    exact_mod_cast v.property.2.1.symm
  simp only [mem_ofPred_eq, direction, div_pow, ← Finset.sum_div,
    h, div_self (pow_ne_zero 2 (ht_pos v).ne'), one_pow]

/-- The identity used for both cap separation and the lower profile estimate. -/
theorem chord_pairing (v w : primitive d) :
    dist (direction v) (direction w) ^ 2 =
      2 * (pairing v w : ℝ) / (height v * height w) := by
  have aux (u : primitive d) : ∑ i : Fin (d+1), direction u i ^ 2 = 1 := by
    have h := direction_sphere u
    rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one] at h
    simpa only [mem_ofPred_eq, one_pow] using h
  have cross : (∑ i : Fin (d+1), direction v i * direction w i) =
      (∑ i : Fin (d+1), (v.val i.castSucc : ℝ) * (w.val i.castSucc : ℝ)) /
      (height v * height w) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => div_mul_div_comm _ _ _ _
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.sub_apply, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    aux, mul_assoc, ← Finset.mul_sum, cross]
  unfold pairing
  push_cast
  have hv := (ht_pos v).ne'
  have hw := (ht_pos w).ne'
  change 1 - 2 * (_ / (height v * height w)) + 1 =
    2 * (height v * height w - _) / (height v * height w)
  field_simp
  ring

theorem pairing_nonneg (v w : primitive d) : 0 ≤ pairing v w := by
  have h := sq_nonneg (dist (direction v) (direction w))
  rw [chord_pairing, le_div_iff₀ (mul_pos (ht_pos v) (ht_pos w)), zero_mul] at h
  exact_mod_cast (show 0 ≤ (pairing v w : ℝ) by linarith)

theorem sigma_probability (d : ℕ) : IsProbabilityMeasure (sigma d) := by
  constructor
  unfold sigma
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (mt Measure.measure_univ_eq_zero.mp (Measure.toSphere_ne_zero _))
    (measure_ne_top _ _)

end SharpDistanceProfilesRationalPointsSpheres
