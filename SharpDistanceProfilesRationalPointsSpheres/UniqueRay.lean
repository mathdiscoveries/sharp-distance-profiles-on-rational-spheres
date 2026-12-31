/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.ThickMeasure
public import SharpDistanceProfilesRationalPointsSpheres.Rotations
public import SharpDistanceProfilesRationalPointsSpheres.Directions

/-!
# Uniqueness of very short rays

Two distinct primitive vectors have positive integral pairing. Thus
their images under one motion cannot both lie in a sufficiently small box.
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

local notation "Q" d:max N:max => Quotient (cosetRel d N)
local notation "π₀" d:max N:max => Quotient.mk (cosetRel d N)
local notation "allClass" d:max N:max => (univ : Set (Ix d → ZMod N))

theorem unique_short_ray {R : ℝ} (hr : (d+2 : ℝ)*(R*R) < 1)
    (g : G d) {v w : primitive d} (hv : rayImage g v (last d) ≤ R)
    (hw : rayImage g w (last d) ≤ R) : v = w := by
  by_contra h
  have hb := form_bound (fun i => (future_bound (ray_future g v) i).trans hv)
    (fun i => (future_bound (ray_future g w) i).trans hw)
  unfold rayImage at hb
  rw [g.property.2.1,pairing_cast] at hb
  have hh : (1 : ℝ) ≤ pairing v w := by
    exact_mod_cast (show (1 : ℤ) ≤ pairing v w from positive_pairing h)
  exact hr.not_ge (hh.trans ((le_abs_self _).trans hb))

theorem short_disjoint {R : ℝ} (hr : (d+2 : ℝ)*(R*R) < 1)
    {S T : Set (Ix d → ℝ)} (hs : ∀ y ∈ S, y (last d) ≤ R)
    (ht : ∀ y ∈ T, y (last d) ≤ R)
    (h : ∀ y, future d y → y ∈ S → y ∈ T → False) :
    Disjoint (rayEvent (allClass d N) S) (rayEvent (allClass d N) T) := by
  apply Set.disjoint_left.mpr
  intro q
  induction q using Quotient.inductionOn with
  | _ g =>
    rw [ray_event_mk,ray_event_mk]
    rintro ⟨v,_,hv⟩ ⟨w,_,hw⟩
    obtain rfl := unique_short_ray hr g (hs _ hv) (ht _ hw)
    exact h _ (ray_future g v) hv hw

theorem flip_axis (hd : 1 ≤ d) :
    ∃ b : G d, ∀ y, (b.val *ᵥ y) (last d) = y (last d) ∧
      (b.val *ᵥ y) (axis d) = - y (axis d) := by
  obtain ⟨b,hb⟩ := coordinate_boost hd (Fin.last d) (X := 1) one_pos
  refine ⟨b,fun y => ?_⟩
  rw [(hb y).1,(hb y).2,ite_eq_left rfl]
  constructor <;> ring

theorem sideways (hd : 1 ≤ d) :
    ∃ b : G d, ∀ y, future d y → 9*y (last d) ≤ 10*y (axis d) →
      (b.val *ᵥ y) (last d) = y (last d) ∧
      |(b.val *ᵥ y) (axis d)| ≤ y (last d)/2 := by
  let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 :=
    ⟨EuclideanSpace.single 0 1,by simp [EuclideanSpace.single]⟩
  obtain ⟨k,_,hk⟩ := sphere_rotations hd
  refine ⟨k x,fun y hy ha => ⟨(hk x y).1,?_⟩⟩
  have e : ((k x).val *ᵥ y) (axis d) = - y (Fin.castSucc (0 : Fin (d+1))) := by
    rw [(hk x y).2]
    simp [x,EuclideanSpace.single,PiLp.single_apply,mul_ite]
  let z := fun i : Fin (d+1) => y i.castSucc ^ 2
  have hne : (0 : Fin (d+1)) ≠ Fin.last d := by simp [Fin.ext_iff]; omega
  have hs : z 0 + z (Fin.last d) ≤ ∑ i, z i := by
    rw [← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)
  have he := hy.2
  simp only [lorentz,← sq,sub_eq_zero] at he
  change y _ ^ 2 + y (axis d) ^ 2 ≤ _ at hs
  rw [e,abs_neg,← sq_le_sq₀ (abs_nonneg _) (half_pos hy.1).le,sq_abs]
  unfold z at hs
  rw [← he] at hs
  nlinarith [hy.1]
end SharpDistanceProfilesRationalPointsSpheres
