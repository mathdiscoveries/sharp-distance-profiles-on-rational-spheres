/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.RotationImage
public import SharpDistanceProfilesRationalPointsSpheres.UniqueRay

/-!
# Transitive isometric action on directions

The inverse axis row gives transitivity, and the Lorentz form on
time-one representatives gives preservation of chord lengths.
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
theorem image_onto (hd : 1 ≤ d) (x : K → Sphere d)
    (hx : ∀ k y, ((k.val⁻¹).val *ᵥ y) (axis d) =
        ∑ i : Fin (d+1), y i.castSucc * (x k).val i) :
    Function.Surjective x := by
  obtain ⟨s,hs⟩ := flip_axis hd
  obtain ⟨l,-,hl⟩ := sphere_rotations hd
  intro w
  let k : K := ⟨(s*l w)⁻¹,K.inv_mem ((hk _).mpr (fun y => by
    rw [← motion_action,(hs _).1,(hl _ _).1]))⟩
  refine ⟨k,Subtype.ext ?_⟩
  ext i
  let z : Vec d := Pi.single i.castSucc 1
  have e := hx k z
  rw [show k.val⁻¹ = s*l w from inv_inv _,← motion_action,(hs _).2,(hl _ _).2,neg_neg] at e
  simpa [z,Pi.single_apply,ite_mul] using e.symm

include hk in
theorem image_isometric (x : K → Sphere d)
    (hx : ∀ k i, (x k).val i = (k.val.val *ᵥ u₊ d) i.castSucc) (m k l : K) :
    dist (x (m*k)) (x (m*l)) = dist (x k) (x l) := by
  have eq (k l : K) : dist (x k) (x l)^2 =
      2 * lorentz d (k.val.val *ᵥ u₊ d) (l.val.val *ᵥ u₊ d) := by
    have ht : (u₊ d) (last d) = 1 := by simp [Ne.symm (Fin.castSucc_ne_last _)]
    rw [Subtype.dist_eq,dist_eq_norm,EuclideanSpace.real_norm_sq_eq,lorentz,
      (hk _).mp k.property,(hk _).mp l.property,ht]
    simp only [PiLp.sub_apply,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      unit_sum,mul_assoc,← Finset.mul_sum,← hx]
    ring
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [eq,eq,Subgroup.coe_mul,Subgroup.coe_mul,← motion_action,← motion_action,
    m.val.property.2.1]

end SharpDistanceProfilesRationalPointsSpheres
