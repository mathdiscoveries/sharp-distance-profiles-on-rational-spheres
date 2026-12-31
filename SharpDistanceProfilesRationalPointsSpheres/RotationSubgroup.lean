/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.LightAxes
public import SharpDistanceProfilesRationalPointsSpheres.Unimodular

/-!
# The rotation subgroup

The time stabilizer is compact by the entry bounds for Lorentz matrices.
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

theorem rotation_subgroup (d : ℕ) :
    ∃ K : Subgroup (G d), CompactSpace K ∧
      ∀ g : G d, g ∈ K ↔ ∀ z, (g.val *ᵥ z) (last d) = z (last d) := by
  let K : Subgroup (G d) := {
    carrier := {g | ∀ z, (g.val *ᵥ z) (last d) = z (last d)}
    one_mem' := fun z => congrFun (one_mulVec z) _
    mul_mem' := by
      intro a b ha hb z
      rw [← motion_action,ha,hb]
    inv_mem' := by
      intro g hg z
      have h := hg ((g⁻¹).val *ᵥ z)
      rw [motion_action,mul_inv_cancel] at h
      exact h.symm.trans (congrFun (one_mulVec z) _) }
  refine ⟨K,?_,fun _ => Iff.rfl⟩
  have hc : IsClosed (K : Set (G d)) := by
    change IsClosed {g : G d | ∀ z, (g.val *ᵥ z) (last d) = z (last d)}
    rw [ofPred_forall]
    exact isClosed_iInter fun z => isClosed_eq (by fun_prop) continuous_const
  have hb : IsCompact {g : G d | ∀ i j, g.val i j ∈ Icc (-1:ℝ) 1} :=
    (motions_closed d).isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc.matrix
  apply isCompact_iff_compactSpace.mp (hb.of_isClosed_subset hc ?_)
  intro g hg i j
  have h := (show ∀ z, (g.val *ᵥ z) (last d) = z (last d) from hg) (e₀ d)
  simp at h
  exact abs_le.mp ((motion_entries g i j).trans h.le)

end SharpDistanceProfilesRationalPointsSpheres
