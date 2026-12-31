/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.LightForm

/-!
# Linear light coordinates and the two axial rays

These calculations give tests for the time orientation of a form isometry.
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

theorem light_projections (d : ℕ) :
    ∃ U W : Vec d →ₗ[ℝ] ℝ, (∀ x, U x = forward x) ∧ (∀ x, W x = backward x) := by
  let p : Ix d → (Vec d →ₗ[ℝ] ℝ) := fun i => LinearMap.proj i
  refine ⟨(2:ℝ)⁻¹ • (p (last d) + p (axis d)),(2:ℝ)⁻¹ • (p (last d) - p (axis d)),?_,?_⟩
  · intro x; simp [forward,p]; ring
  · intro x; simp [backward,p]; ring

theorem minus_coordinates (d : ℕ) :
    forward (u₋ d) = 0 ∧ backward (u₋ d) = 1 ∧
    ∀ i : Fin d, (u₋ d) (trn i) = 0 := by
  simp [forward,backward,Fin.castSucc_ne_last,Ne.symm (Fin.castSucc_ne_last _)]

theorem plus_coordinates (d : ℕ) :
    forward (u₊ d) = 1 ∧ backward (u₊ d) = 0 ∧
    ∀ i : Fin d, (u₊ d) (trn i) = 0 := by
  simp [forward,backward,Fin.castSucc_ne_last,Ne.symm (Fin.castSucc_ne_last _)]

theorem time_light (x : Vec d) : x (last d) = forward x + backward x := by
  unfold forward backward; ring

theorem minus_future (d : ℕ) : future d (u₋ d) := by
  obtain ⟨h,k,l⟩ := minus_coordinates d
  simp [future,light_form,time_light,h,k,l]

theorem plus_future (d : ℕ) : future d (u₊ d) := by
  obtain ⟨h,k,l⟩ := plus_coordinates d
  simp [future,light_form,time_light,h,k,l]

end SharpDistanceProfilesRationalPointsSpheres
