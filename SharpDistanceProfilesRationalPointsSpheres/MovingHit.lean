/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Moving
public import SharpDistanceProfilesRationalPointsSpheres.Windows

/-!
# Strict tails as avoidance probabilities

Nonempty finite windows admit nearest neighbors. With the two coordinate
identities from the axial boost the closed nearest-distance test is exactly
a moving hit.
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
local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

theorem nearest_test {L T t : ℝ} (hT : 0 < T) (ht : 0 ≤ t)
    (hw : ∃ w, inWindow A L T w) (x : Sphere d) :
    ENNReal.ofReal T * nearest A L T x ≤ ENNReal.ofReal t ↔
      ∃ w, inWindow A L T w ∧ T * dist x.val (direction w) ≤ t := by
  let D := {v | inWindow A L T v}
  have hf : D.Finite := (finite_section T).subset (fun _ h => h.2.2)
  have hn : D.Nonempty := hw
  constructor
  · intro h
    obtain ⟨_,⟨w,hh,rfl⟩,he⟩ := (hf.image direction).isCompact.exists_infEDist_eq_edist
      (hn.image direction) x.val
    refine ⟨w,hh,?_⟩
    change nearest A L T x = _ at he
    rwa [he,edist_dist,← ENNReal.ofReal_mul hT.le,ENNReal.ofReal_le_ofReal_iff ht] at h
  · rintro ⟨w,hh,he⟩
    have hm : direction w ∈ direction '' D := ⟨w,hh,rfl⟩
    apply le_trans (mul_le_mul_right (Metric.infEDist_le_edist_of_mem hm) _)
    rw [edist_dist,← ENNReal.ofReal_mul hT.le,ENNReal.ofReal_le_ofReal_iff ht]
    exact he

theorem moving_hit {α T t : ℝ} (hT : 0 < T) (ht : 0 ≤ t)
    (hw : ∃ w, inWindow A (α*T) T w) (x : Sphere d) (g : motions d)
    (he : ∀ w : primitive d, let y := rayImage g w
          forward y + backward y / T^2 = height w / T ∧
          4 * backward y = T * height w * dist x.val (direction w)^2) :
    ENNReal.ofReal t < ENNReal.ofReal T * nearest A (α*T) T x ↔
      Quotient.mk (cosetRel d N) g ∉ rayEvent A (moving α t T) := by
  rw [← not_le,nearest_test hT ht hw,ray_event_mk,not_iff_not]
  apply exists_congr
  intro w
  simp only [inWindow,moving,mem_ofPred_eq,(he w).1,(he w).2,le_div_iff₀ hT,div_le_iff₀ hT,one_mul,
    and_assoc]
  have e : T * height w * dist x.val (direction w)^2 * T =
      (T * dist x.val (direction w))^2 * height w := by ring
  rw [← mul_div_assoc,le_div_iff₀ hT,e,mul_le_mul_iff_left₀ (ht_pos w),sq_le_sq₀ (mul_nonneg hT.le dist_nonneg) ht]

end SharpDistanceProfilesRationalPointsSpheres
