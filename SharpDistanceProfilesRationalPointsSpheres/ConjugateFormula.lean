/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.RotationFactor

/-!
# Conjugation by diagonal boosts

Separate the expanding term before applying a line stabilizer.
The remaining vector depends continuously on inverse boost size.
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

variable {a : ℝ → G d} (ha : ∀ T : ℝ, 0 < T → ∀ x : Vec d,
      forward ((a T).val *ᵥ x) = forward x / T ∧
      backward ((a T).val *ᵥ x) = T * backward x ∧
      ∀ i : Fin d, ((a T).val *ᵥ x) (trn i) = x (trn i))

include hp in
theorem stabilizer_backward (g : P) (x : Vec d) :
    backward (g.val.val *ᵥ x) =
      backward (g.val.val *ᵥ u₋ d) * backward x := by
  obtain ⟨c,hc⟩ := (hp _).mp (P.inv_mem g.property)
  have h (y : Vec d) : backward (g.val.val *ᵥ y) = c * backward y := by
    have e := g.val.property.2.1 y ((g.val⁻¹).val *ᵥ u₊ d)
    rw [motion_action,mul_inv_cancel,show (1 : G d).val = 1 by rfl,one_mulVec,hc] at e
    obtain ⟨hU,hW,hz⟩ := plus_coordinates d
    have e' (v : Vec d) : lorentz d v (u₊ d) = 2*backward v := by
      rw [light_form,hU,hW]; simp [hz]
    have h' : lorentz d y (c • u₊ d) = c * lorentz d y (u₊ d) := by
      simp only [lorentz,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.mul_sum]
      simp only [mul_left_comm c]
    rw [e',h',e'] at e
    linarith
  rw [h,h,(minus_coordinates d).2.1,mul_one]

include ha hp in
theorem conjugate_formula (g : P) (x : Vec d) {T : ℝ} (ht : 0 < T) :
    let y := x - forward x • u₊ d + ((T⁻¹-1)*backward x) • u₋ d
    let z := (a T * g.val * (a T)⁻¹).val *ᵥ x
    forward z = forward (g.val.val *ᵥ y) * T⁻¹ +
      forward x * forward (g.val.val *ᵥ u₊ d) ∧
    backward z = backward (g.val.val *ᵥ u₋ d) * backward x ∧
    ∀ i : Fin d, z (trn i) = (g.val.val *ᵥ y) (trn i) := by
  intro y z
  have hz' := (minus_coordinates d).2.2
  obtain ⟨U,W,hu,hw⟩ := light_projections d
  have e : ((a T)⁻¹).val *ᵥ x = y + (T * forward x) • u₊ d := by
    suffices he : (a T).val *ᵥ (y + (T * forward x) • u₊ d) = x by
      have h := congrArg (fun t => ((a T)⁻¹).val *ᵥ t) he
      simpa only [motion_action,inv_mul_cancel,show (1 : G d).val = 1 by rfl,one_mulVec] using h.symm
    apply light_ext
    · rw [(ha _ ht _).1]
      simp only [y,← hu,map_add,map_sub,map_smul,smul_eq_mul]
      simp [hu,forward,Fin.castSucc_ne_last,Ne.symm (Fin.castSucc_ne_last _)]
      field_simp
      ring
    · rw [(ha _ ht _).2.1]
      simp only [y,← hw,map_add,map_sub,map_smul,smul_eq_mul]
      simp [hw,backward,Fin.castSucc_ne_last,Ne.symm (Fin.castSucc_ne_last _)]
      field_simp
      ring
    · intro i
      rw [(ha _ ht _).2.2]
      simp [y,hz']
  obtain ⟨c,hc⟩ := (hp _).mp g.property
  unfold z
  simp only [← motion_action,(ha T ht _).1,(ha T ht _).2.1,(ha T ht _).2.2]
  refine ⟨?_,?_,fun i => ?_⟩
  · rw [e,mulVec_add,mulVec_smul]
    simp only [← hu,map_add,map_smul,smul_eq_mul]
    field_simp

  · rw [stabilizer_backward hp]
    have h := (ha T ht (((a T)⁻¹).val *ᵥ x)).2.1
    rw [motion_action,mul_inv_cancel,show (1 : G d).val = 1 by rfl,one_mulVec] at h
    conv => rhs; rw [h]
    ring
  · rw [e,mulVec_add,mulVec_smul,hc]
    simp

end SharpDistanceProfilesRationalPointsSpheres
