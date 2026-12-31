/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Generation

/-!
# Mautner phenomenon in the determinant-one future group

A continuous displacement function on the group detects the stabilizer.
Invariance under the contracting conjugates suffices.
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

variable {p m : (Fin d → ℝ) → G d} {a : ℝ → G d}
    (hp : ∀ (v : Fin d → ℝ) (x : Vec d),
      forward ((p v).val *ᵥ x) = forward x ∧
      backward ((p v).val *ᵥ x) = backward x +
        (∑ i : Fin d, v i * (x (trn i) + forward x * v i)) ∧
      ∀ i : Fin d, ((p v).val *ᵥ x) (trn i) = x (trn i) + 2 * forward x * v i)
    (hm : ∀ (v : Fin d → ℝ) (x : Vec d),
      backward ((m v).val *ᵥ x) = backward x ∧
      forward ((m v).val *ᵥ x) = forward x +
        (∑ i : Fin d, v i * (x (trn i) + backward x * v i)) ∧
      ∀ i : Fin d, ((m v).val *ᵥ x) (trn i) = x (trn i) + 2 * backward x * v i)
    (ha : ∀ T : ℝ, 0 < T → ∀ x : Vec d,
      forward ((a T).val *ᵥ x) = forward x / T ∧
      backward ((a T).val *ᵥ x) = T * backward x ∧
      ∀ i : Fin d, ((a T).val *ᵥ x) (trn i) = x (trn i))

include hp in
theorem mautner (hd : 1 ≤ d) (H : Subgroup (G d))
    (f : G d → ℝ) (hc : Continuous f) (hz : ∀ g, f g = 0 ↔ g ∈ H)
    (hi : ∀ g ∈ H, ∀ h ∈ H, ∀ b, f (g*b*h) = f b)
    (hs : ∀ v, p v ∈ H) (g : G d) : g ∈ H := by
  obtain ⟨m,hm'⟩ := plus_translations d
  obtain ⟨a,ha'⟩ := light_boosts d
  obtain ⟨hb,ht⟩ := stabilizer_enlargement hp hm' ha' hd H f hc hz hi hs
  obtain ⟨R,_,_,h,_⟩ := exchange_axes d
  exact generate_all H R h (straighten hp hm' ha' H hs ht hb R h) g

end SharpDistanceProfilesRationalPointsSpheres
