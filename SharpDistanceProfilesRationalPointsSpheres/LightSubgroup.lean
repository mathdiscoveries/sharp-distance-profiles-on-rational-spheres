/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.LightAxes
public import SharpDistanceProfilesRationalPointsSpheres.Unimodular

/-!
# Stabilizer of the forward light direction

The stabilizer of the line is closed, with the multiplier recovered
from the time coordinate of the image of the light vector.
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

theorem light_subgroup (d : ℕ) :
    ∃ P : Subgroup (G d), LocallyCompactSpace P ∧
      ∀ g : G d, g ∈ P ↔ ∃ c : ℝ, g.val *ᵥ u₊ d = c • u₊ d := by
  have hu : (u₊ d) (last d) = 1 := by simp [Ne.symm (Fin.castSucc_ne_last _)]
  let P : Subgroup (G d) := {
    carrier := {g | ∃ c : ℝ, g.val *ᵥ u₊ d = c • u₊ d}
    one_mem' := ⟨1,(one_mulVec _).trans (one_smul _ _).symm⟩
    mul_mem' := by
      rintro a b ⟨c,hc⟩ ⟨e,he⟩
      exact ⟨e*c,by rw [← motion_action,he,mulVec_smul,hc,smul_smul]⟩
    inv_mem' := by
      rintro g ⟨c,hc⟩
      have hp := ((g.property.2.2 _).mpr (plus_future d)).1
      rw [hc,Pi.smul_apply,smul_eq_mul,hu,mul_one] at hp
      refine ⟨c⁻¹,?_⟩
      have he := congrArg (fun z => (g⁻¹).val *ᵥ z) hc
      simp only [motion_action,inv_mul_cancel,mulVec_smul] at he
      rw [show (1 : G d).val = 1 by rfl,one_mulVec] at he
      exact (inv_smul_eq_iff₀ hp.ne').mpr he |>.symm }
  refine ⟨P,?_,fun _ => Iff.rfl⟩
  have eq : (P : Set (G d)) = {g | g.val *ᵥ u₊ d =
      (g.val *ᵥ u₊ d) (last d) • u₊ d} := by
    ext g
    constructor
    · rintro ⟨c,hc⟩
      simp only [mem_ofPred_eq,hc,Pi.smul_apply,smul_eq_mul,hu,mul_one]
    · exact fun h => ⟨_,h⟩
  have hh : IsClosed (P : Set (G d)) := by
    rw [eq]
    exact isClosed_eq (by fun_prop) (by fun_prop)
  exact hh.locallyCompactSpace

end SharpDistanceProfilesRationalPointsSpheres
