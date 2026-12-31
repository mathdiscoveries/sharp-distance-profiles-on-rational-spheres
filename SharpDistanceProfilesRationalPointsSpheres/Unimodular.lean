/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Adjustment
public import SharpDistanceProfilesRationalPointsSpheres.TimeBox

/-!
# Unimodularity

The time stabilizer preserves a neighborhood of finite positive
Haar measure by right translations. The adjustment by rotations
then gives triviality of the modular character everywhere.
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

open MeasureTheory.Measure
open scoped NNReal

theorem haar_rotation (μ : Measure (G d)) [μ.IsHaarMeasure] (k : G d)
    (hk : k.val *ᵥ e₀ d = e₀ d) :
    modularCharacter k = 1 := by
  let B := {g : G d | g.val (last d) (last d) < 2}
  obtain ⟨hm,hp,hf⟩ := time_box d μ
  have hB : (· * k) ⁻¹' B = B := by
    ext g
    have he : (g*k).val *ᵥ e₀ d = g.val *ᵥ e₀ d := by rw [← motion_action,hk]
    have hh := congrFun he (last d)
    simp only [mulVec_single_one] at hh
    change (g*k).val (last d) (last d) < 2 ↔ g.val (last d) (last d) < 2
    exact iff_of_eq (congrArg (· < (2:ℝ)) hh)
  have he : μ.map (· * k) = modularCharacter k • μ := by
    rw [show modularCharacter k = modularCharacterFun k from rfl,
      modularCharacterFun_eq_haarScalarFactor μ]
    exact isMulLeftInvariant_eq_smul _ _
  have hh := congrArg (fun ν : Measure (G d) => ν B) he
  change (μ.map (· * k)) B = (modularCharacter k • μ) B at hh
  rw [Measure.map_apply (measurable_mul_const k) hm,hB,Measure.smul_apply,
    ENNReal.smul_def,smul_eq_mul] at hh
  apply ENNReal.coe_injective
  rw [ENNReal.coe_one]
  exact (ENNReal.mul_left_inj hp.ne' hf.ne).mp (hh.symm.trans (one_mul _).symm)

theorem motion_unimodular (hd : 1 ≤ d) (μ : Measure (G d)) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by
  constructor
  intro g
  obtain ⟨k,hk,he⟩ := rotation_adjustment hd g
  have hs := haar_rotation μ _ he
  rw [map_pow,map_mul,haar_rotation μ k hk,mul_one] at hs
  have hh : modularCharacter g = 1 := by
    apply (sq_eq_sq₀ bot_le bot_le).mp
    simpa only [one_pow] using hs
  have hi := isMulLeftInvariant_eq_smul (μ.map (· * g)) μ
  rw [← modularCharacterFun_eq_haarScalarFactor,
    show modularCharacterFun g = 1 from hh,one_smul] at hi
  exact hi
end SharpDistanceProfilesRationalPointsSpheres
