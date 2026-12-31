/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.MotionGroup
public import SharpDistanceProfilesRationalPointsSpheres.Rotations

/-!
# Rotation of time columns to a common meridian

Two vectors with equal time and equal Lorentz square have the same
image after suitable rotations. Apply this to a motion and its inverse.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Ix" d:max => Fin (d+2)
local notation "Mat" d:max => Matrix (Ix d) (Ix d) ℝ
local notation "ZMat" d:max => Matrix (Ix d) (Ix d) ℤ
local notation "last" d:max => Fin.last (d+1)
open Matrix
open scoped Topology
local notation "axis" d:max => Fin.castSucc (Fin.last d)
local notation "G" d:max => (motions d)
local notation "e₀" d:max => (Pi.single (last d) 1 : Ix d → ℝ)

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

theorem align_space (hd : 1 ≤ d) (y : Ix d → ℝ) :
    ∃ k : G d, (∀ z, (k.val *ᵥ z) (last d) = z (last d)) ∧
      ∀ j : Fin (d+1), (k.val *ᵥ y) j.castSucc =
        if j = Fin.last d then -Real.sqrt (∑ l : Fin (d+1), y l.castSucc ^ 2) else 0 := by
  let S := ∑ l : Fin (d+1), y l.castSucc ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hS.eq_or_lt with hs|hs
  · refine ⟨1,fun z => congrFun (one_mulVec z) _,fun j => ?_⟩
    change ((1 : Mat d) *ᵥ y) _ = if j = Fin.last d then -Real.sqrt S else 0
    rw [one_mulVec,← hs,Real.sqrt_zero,neg_zero,ite_self]
    have h : y j.castSucc ^ 2 ≤ S := Finset.single_le_sum
      (f := fun l : Fin (d+1) => y l.castSucc ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    nlinarith
  let x : Space d := WithLp.toLp 2 (fun i : Fin (d+1) => y i.castSucc / Real.sqrt S)
  have hx : x ∈ Metric.sphere (0 : Space d) 1 := by
    simp only [EuclideanSpace.sphere_zero_eq 1 zero_le_one,mem_ofPred_eq,one_pow]
    change ∑ i : Fin (d+1), (y i.castSucc / Real.sqrt S)^2 = 1
    simp_rw [div_pow,Real.sq_sqrt hS]
    exact (Finset.sum_div _ _ _).symm.trans (div_self hs.ne')
  obtain ⟨r,_,hr⟩ := sphere_rotations hd
  let k := r ⟨x,hx⟩
  have ht (z) : (k.val *ᵥ z) (last d) = z (last d) := (hr _ z).1
  have ha : (k.val *ᵥ y) (axis d) = -Real.sqrt S := by
    rw [(hr ⟨x,hx⟩ y).2]
    change -(∑ i : Fin (d+1), y i.castSucc * (y i.castSucc / Real.sqrt S)) = _
    simp_rw [← mul_div_assoc,← sq]
    rw [← Finset.sum_div]
    congr 1
    exact (div_eq_iff (Real.sqrt_pos.mpr hs).ne').mpr (Real.mul_self_sqrt hS).symm
  refine ⟨k,ht,fun j => ?_⟩
  by_cases hj : j = Fin.last d
  · rw [ite_eq_left hj,hj]; exact ha
  rw [ite_eq_right hj]
  have he : ∑ l : Fin (d+1), (k.val *ᵥ y) l.castSucc ^ 2 = S := by
    have h := k.property.2.1 y y
    simp only [lorentz,ht,← sq,sub_right_inj] at h
    exact h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last d)),ha,neg_sq,
    Real.sq_sqrt hS] at he
  have hh := Finset.single_le_sum (f := fun l : Fin (d+1) => (k.val *ᵥ y) l.castSucc ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
  nlinarith
end SharpDistanceProfilesRationalPointsSpheres
