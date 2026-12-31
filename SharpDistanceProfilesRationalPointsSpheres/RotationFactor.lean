/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.LightSubgroup
public import SharpDistanceProfilesRationalPointsSpheres.RotationSubgroup

/-!
# Rotation and light stabilizer factorization

Align the inverse image of the distinguished ray with the axis and
absorb its positive scale into the line stabilizer.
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

local notation "trn" i:max => Fin.castSucc (Fin.castSucc i)
local notation "Vec" d:max => (Ix d → ℝ)
local notation "u₊" d:max => ((e₀ d) + Pi.single (axis d) 1 : Vec d)
local notation "u₋" d:max => ((e₀ d) - Pi.single (axis d) 1 : Vec d)

variable {P K : Subgroup (G d)}
    (hp : ∀ g : G d, g ∈ P ↔ ∃ c : ℝ, g.val *ᵥ u₊ d = c • u₊ d)
    (hk : ∀ g : G d, g ∈ K ↔ ∀ z, (g.val *ᵥ z) (last d) = z (last d))

include hp hk in
theorem rotation_factor (hd : 1 ≤ d) (g : G d) :
    ∃ p : P, ∃ k : K, g = p.val * k.val⁻¹ := by
  let x := (g⁻¹).val *ᵥ u₊ d
  have hx : future d x := ((g⁻¹).property.2.2 _).mpr (plus_future d)
  obtain ⟨r,hr,he⟩ := align_space hd (-x)
  have hs : Real.sqrt (∑ i : Fin (d+1), (-x) i.castSucc ^ 2) = x (last d) := by
    have h := hx.2
    simp only [lorentz,← sq] at h
    simp only [Pi.neg_apply,neg_sq,← sub_eq_zero.mp h,Real.sqrt_sq hx.1.le]
  have er : r.val *ᵥ x = x (last d) • u₊ d := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [hr,Ne.symm (Fin.castSucc_ne_last _)]
    · have h := he j
      rw [hs,mulVec_neg,Pi.neg_apply] at h
      simp [Fin.castSucc_ne_last,Pi.single_apply] at h ⊢
      split_ifs at h ⊢ <;> simp_all
  have hr' : r ∈ K := (hk _).mpr hr
  refine ⟨⟨g*r⁻¹,(hp _).mpr ⟨(x (last d))⁻¹,?_⟩⟩,⟨r⁻¹,K.inv_mem hr'⟩,?_⟩
  · have h := congrArg (fun y => (g*r⁻¹).val *ᵥ y) er
    simp only [x,motion_action,mulVec_smul,mul_assoc,inv_mul_cancel_left,mul_inv_cancel,
      show (1 : G d).val = 1 by rfl, one_mulVec] at h
    exact ((inv_smul_eq_iff₀ hx.1.ne').mpr h).symm
  · exact (mul_inv_cancel_right g r⁻¹).symm

end SharpDistanceProfilesRationalPointsSpheres
