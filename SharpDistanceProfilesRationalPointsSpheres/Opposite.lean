/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Translations

/-!
# Opposite translations

Conjugating the first family by a spatial reflection exchanges the
two light rays. The two determinants from the reflection cancel.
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

theorem exchange_axes (d : ℕ) :
    ∃ R : Mat d, R * R = 1 ∧ (∀ x y, lorentz d (R *ᵥ x) (R *ᵥ y) = lorentz d x y) ∧
      (∀ x, forward (R *ᵥ x) = backward x ∧ backward (R *ᵥ x) = forward x ∧
        ∀ i : Fin d, (R *ᵥ x) (trn i) = x (trn i)) ∧
      ∀ x, future d (R *ᵥ x) ↔ future d x := by
  obtain ⟨U,W,hU,hW⟩ := light_projections d
  obtain ⟨R,h⟩ := light_linear W U (fun i => LinearMap.proj (trn i))
  simp only [hU,hW,LinearMap.proj_apply] at h
  have hf (x y : Vec d) : lorentz d (R *ᵥ x) (R *ᵥ y) = lorentz d x y := by
    simp only [light_form,(h x).1,(h x).2.1,(h x).2.2,(h y).1,(h y).2.1,(h y).2.2]
    ring
  refine ⟨R,?_,hf,h,?_⟩
  · have e (x : Vec d) : (R * R) *ᵥ x = x := by
      rw [← mulVec_mulVec]
      apply light_ext <;> simp only [(h (R *ᵥ x)).1,(h (R *ᵥ x)).2.1,(h (R *ᵥ x)).2.2,
        (h x).1,(h x).2.1,(h x).2.2,implies_true]
    ext i j
    simpa [Matrix.one_apply,Pi.single_apply] using congrFun (e (Pi.single j 1)) i
  · intro x
    simp only [future,hf,time_light,(h x).1,(h x).2.1,add_comm]

theorem plus_translations (d : ℕ) :
    ∃ p : (Fin d → ℝ) → G d, ∀ (v : Fin d → ℝ) (x : Vec d),
      backward ((p v).val *ᵥ x) = backward x ∧
      forward ((p v).val *ᵥ x) = forward x +
        (∑ i : Fin d, v i * (x (trn i) + backward x * v i)) ∧
      ∀ i : Fin d, ((p v).val *ᵥ x) (trn i) = x (trn i) + 2 * backward x * v i := by
  obtain ⟨R,hR,hf,h,ht⟩ := exchange_axes d
  obtain ⟨p,hp⟩ := minus_translations d
  have hm (v : Fin d → ℝ) : R * (p v).val * R ∈ motions d := by
    refine ⟨?_,?_,?_⟩
    · rw [det_mul,det_mul,(p v).property.1,mul_one,← det_mul,hR,det_one]
    · intro x y
      simp only [← mulVec_mulVec,hf,(p v).property.2.1]
    · intro x
      simp only [← mulVec_mulVec,ht,(p v).property.2.2]
  refine ⟨fun v => ⟨_,hm v⟩,fun v x => ?_⟩
  obtain ⟨a,b,c⟩ := hp v (R *ᵥ x)
  obtain ⟨e,f,g⟩ := h ((p v).val *ᵥ (R *ᵥ x))
  simp only [← mulVec_mulVec,e,f,g,a,b,c,(h x).1,(h x).2.1,(h x).2.2,implies_true,and_self]

end SharpDistanceProfilesRationalPointsSpheres
