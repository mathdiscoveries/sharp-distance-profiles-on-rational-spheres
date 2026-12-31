/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.LightAxes

/-!
# Positive diagonal boosts in the light basis

The shrinking and expanding coordinates acquire reciprocal factors.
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

theorem light_boosts (d : ℕ) :
    ∃ a : ℝ → G d, ∀ T : ℝ, 0 < T → ∀ x : Vec d,
      forward ((a T).val *ᵥ x) = forward x / T ∧
      backward ((a T).val *ᵥ x) = T * backward x ∧
      ∀ i : Fin d, ((a T).val *ᵥ x) (trn i) = x (trn i) := by
  obtain ⟨U,W,hU,hW⟩ := light_projections d
  choose P h using fun T : ℝ => light_linear (T⁻¹ • U) (T • W)
    (fun i => LinearMap.proj (trn i))
  simp only [LinearMap.smul_apply,smul_eq_mul,hU,hW,LinearMap.proj_apply] at h
  have hf (T : ℝ) (ht : 0 < T) (x y : Vec d) :
      lorentz d (P T *ᵥ x) (P T *ᵥ y) = lorentz d x y := by
    obtain ⟨a,b,c⟩ := h T x
    obtain ⟨e,f,g⟩ := h T y
    simp only [light_form,a,b,c,e,f,g]
    field_simp
  have hm (T : ℝ) (ht : 0 < T) : P T ∈ motions d := by
    let r := Real.sqrt T
    have hr : 0 < r := Real.sqrt_pos.mpr ht
    have hs : P T = P r * P r := by
      have aux (x : Vec d) : P T *ᵥ x = (P r * P r) *ᵥ x := by
        rw [← mulVec_mulVec]
        obtain ⟨a,b,c⟩ := h r x
        have hrr : r*r = T := Real.mul_self_sqrt ht.le
        apply light_ext
        · rw [(h T x).1,(h r _).1,a,← mul_assoc,← mul_inv, hrr]
        · rw [(h T x).2.1,(h r _).2.1,b,← mul_assoc,hrr]
        · intro i; rw [(h T x).2.2,(h r _).2.2,c]
      ext i j
      simpa using congrFun (aux (Pi.single j 1)) i
    refine ⟨?_,hf T ht,time_orientation (hf T ht) (minus_future d) ?_⟩
    · rw [hs,det_mul,← sq,← sq_abs,form_det (hf _ hr),one_pow]
    · obtain ⟨a,b,_⟩ := minus_coordinates d
      simp only [future,hf T ht,(minus_future d).2,time_light,(h T _).1,(h T _).2.1,a,b]
      simpa using ht
  refine ⟨fun T => if ht : 0 < T then ⟨_,hm T ht⟩ else 1,fun T ht x => ?_⟩
  simp only [dite_eq_left ht]
  exact ⟨by rw [(h T x).1,div_eq_mul_inv,mul_comm],(h T x).2⟩

end SharpDistanceProfilesRationalPointsSpheres
