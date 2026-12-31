/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.RotationsOpen
public import SharpDistanceProfilesRationalPointsSpheres.Rotations

/-!
# Image of the positive axis under rotations

Recover the spherical point from the forward light vector and its
coordinates from the axis row of the inverse rotation.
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

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1
open Metric TopologicalSpace
variable {K : Subgroup (G d)}
    (hk : ∀ g : G d, g ∈ K ↔ ∀ z, (g.val *ᵥ z) (last d) = z (last d))

include hk in
theorem rotation_image :
    ∃ x : K → Sphere d, Continuous x ∧
      (∀ k i, (x k).val i = (k.val.val *ᵥ u₊ d) i.castSucc) ∧
      (∀ k y, ((k.val⁻¹).val *ᵥ y) (axis d) =
        ∑ i : Fin (d+1), y i.castSucc * (x k).val i) := by
  let z (k : K) := k.val.val *ᵥ u₊ d
  have ht (k : K) : z k (last d) = 1 := by
    unfold z
    rw [(hk _).mp k.property]
    simp [Ne.symm (Fin.castSucc_ne_last _)]
  let f (k : K) : Space d := WithLp.toLp 2 (fun i => z k i.castSucc)
  have hf (k : K) : f k ∈ sphere (0 : Space d) 1 := by
    have he : lorentz d (z k) (z k) = 0 := ((k.val.property.2.2 _).mpr (plus_future d)).2
    simp only [lorentz,ht,← sq,one_pow] at he
    rw [mem_sphere_zero_iff_norm,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq,one_pow]
    exact (sub_eq_zero.mp he).symm
  refine ⟨fun k => ⟨_,hf k⟩,?_,fun _ _ => rfl,?_⟩
  · apply Continuous.subtype_mk
    unfold f z
    fun_prop
  intro k y
  have h := k.val.property.2.1 ((k.val⁻¹).val *ᵥ y) (u₊ d)
  rw [motion_action,mul_inv_cancel,show (1 : G d).val = 1 by rfl,one_mulVec] at h
  change lorentz d y (z k) = _ at h
  simp only [lorentz,ht,(hk _).mp (K.inv_mem k.property),Pi.add_apply,Pi.single_apply,
    Fin.castSucc_ne_last,Ne.symm (Fin.castSucc_ne_last _),Fin.castSucc_inj,
    ite_true,ite_false,zero_add,add_zero,mul_one,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,sub_right_inj] at h
  exact h.symm

end SharpDistanceProfilesRationalPointsSpheres
