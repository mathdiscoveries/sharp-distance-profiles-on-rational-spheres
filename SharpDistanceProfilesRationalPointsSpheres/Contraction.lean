/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Scaling

/-!
# Contraction under inverse boosts

These are the translations that become trivial after transport
back along the diagonal flow.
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
theorem contracting_zero {α : Type} {l : Filter α} {v : α → Fin d → ℝ}
    (hv : ∀ i, Tendsto (fun t => v t i) l (𝓝 0)) :
    Tendsto (fun t => p (v t)) l (𝓝 1) := by
  have e (x : Vec d) : (1 : G d).val *ᵥ x = x := one_mulVec _
  apply motion_tendsto
  · intro x
    simp only [e,(hp _ _).1]
    exact tendsto_const_nhds
  · intro x
    simp only [e,(hp _ _).2.1]
    have ht (i : Fin d) := (hv i).mul (((hv i).const_mul (forward x)).const_add (x (trn i)))
    simpa using (tendsto_finsetSum Finset.univ (fun i _ => ht i)).const_add (backward x)
  · intro x i
    simp only [e,(hp _ _).2.2]
    simpa using ((hv i).const_mul (2 * forward x)).const_add (x (trn i))

include hp ha in
theorem contracting_scale (v : Fin d → ℝ) {T : ℝ} (ht : 0 < T) :
    p v * a T = a T * p (fun i => v i / T) := by
  apply motion_ext
  intro x
  simp only [← motion_action]
  apply light_ext
  · rw [(hp _ _).1,(ha _ ht _).1,(ha _ ht _).1,(hp _ _).1]
  · simp only [(ha _ ht _).1,(hp _ _).2.1,(ha _ ht _).2.2,(ha _ ht _).2.1]
    rw [mul_add,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intros; field_simp
  · intro i
    simp only [(ha _ ht _).2.2,(hp _ _).2.2,(ha _ ht _).1]
    field_simp

end SharpDistanceProfilesRationalPointsSpheres
