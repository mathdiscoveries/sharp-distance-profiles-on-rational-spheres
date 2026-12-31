/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Straighten
public import SharpDistanceProfilesRationalPointsSpheres.Parabolic

/-!
# Reflection in a spacelike normal followed by axial reflection

The product matches two vectors of the same norm fixed by axial
reflection, while preserving previously matched basis vectors.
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

variable (H : Subgroup (G d)) (R : Mat d)
    (h : ∀ x, forward (R *ᵥ x) = backward x ∧ backward (R *ᵥ x) = forward x ∧
        ∀ i : Fin d, (R *ᵥ x) (trn i) = x (trn i))
    (hs : ∀ x : Vec d, lorentz d x x < 0 →
      ∃ g ∈ H, ∃ k ∈ H, (∀ z, R *ᵥ (g.val *ᵥ z) = k.val *ᵥ (R *ᵥ z)) ∧
        R *ᵥ (g.val *ᵥ x) = -(g.val *ᵥ x))

include h in
theorem orthogonal_fixed (x : Vec d) (hx : lorentz d x x < 0) (he : R *ᵥ x = -x)
    (y : Vec d) (hy : lorentz d x y = 0) : R *ᵥ y = y := by
  obtain ⟨a,b,c⟩ := h x
  rw [he] at a c
  have hz (i : Fin d) : x (trn i) = 0 := by
    have hi := c i
    rw [Pi.neg_apply] at hi
    linarith
  have hf : backward x = -forward x := by rw [← a]; simp [forward]; ring
  simp only [light_form,hz,hf,zero_mul,Finset.sum_const_zero,sub_zero] at hx hy
  have hu : forward x ≠ 0 := by intro h0; simp [h0] at hx
  have hh : forward x * (backward y - forward y) = 0 := by linarith
  have hk := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hu)
  exact light_ext ((h y).1.trans hk) ((h y).2.1.trans hk.symm) (h y).2.2

include h hs in
theorem match_reflection (x y : Vec d) (he : lorentz d x x = lorentz d y y)
    (hn : lorentz d (x-y) (x-y) < 0) (hy : R *ᵥ y = y) :
    ∃ b ∈ H, b.val *ᵥ x = y ∧
      ∀ u, R *ᵥ u = u → lorentz d (x-y) u = 0 → b.val *ᵥ u = u := by
  obtain ⟨g,hg,k,hk,hc,ha⟩ := hs _ hn
  have hz (u) (hu : lorentz d (x-y) u = 0) : R *ᵥ (g.val *ᵥ u) = g.val *ᵥ u :=
    orthogonal_fixed R h _ (by rw [g.property.2.1]; exact hn) ha _
      (by rw [g.property.2.1]; exact hu)
  have ht : R *ᵥ (g.val *ᵥ (x+y)) = g.val *ᵥ (x+y) := by
    apply hz
    rw [form_comm,form_add,form_comm x,form_sub,form_comm y (x-y),form_sub,form_comm y x,he]
    ring
  have hm : g.val *ᵥ x = k.val *ᵥ y := by
    rw [← hy,← hc]
    simp only [mulVec_add,mulVec_sub] at ht ha
    funext i
    have h₁ := congrFun ht i
    have h₂ := congrFun ha i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply] at h₁ h₂
    linarith
  refine ⟨k⁻¹ * g,H.mul_mem (H.inv_mem hk) hg,?_,?_⟩
  · rw [← motion_action,hm,motion_action,inv_mul_cancel]
    exact one_mulVec _
  · intro u hu h0
    have h₁ := hz u h0
    rw [hc,hu] at h₁
    rw [← motion_action,← h₁,motion_action,inv_mul_cancel]
    exact one_mulVec _

end SharpDistanceProfilesRationalPointsSpheres
