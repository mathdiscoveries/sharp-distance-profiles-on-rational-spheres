/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.RotationSigma
public import SharpDistanceProfilesRationalPointsSpheres.SphericalLaw

/-!
# Limit law for fixed height fractions

Combine the open-set bound on boosted Haar rotations with the null
boundary argument for the moving ray test.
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

open TopologicalSpace

theorem quotient_law (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    (μ : Measure (Quotient (cosetRel d N))) [IsProbabilityMeasure μ]
    (hi : ∀ (a : motions d) (E : Set (Quotient (cosetRel d N))),
      MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E)
    {α : ℝ} (hα : α ∈ Ico (0:ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun T => tail A (α*T) T t) atTop
      (𝓝 (μ.real {q | ENNReal.ofReal t < limitY A α q})) := by
  obtain ⟨P,hP,hp⟩ := light_subgroup d
  obtain ⟨K,hK,hk⟩ := rotation_subgroup d
  obtain ⟨a,hb⟩ := light_boosts d
  obtain ⟨s,hs⟩ := flip_axis hd
  have : BorelSpace K := inferInstanceAs (BorelSpace (Subtype (· ∈ K)))
  let V : PositiveCompacts K := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  let κ := Measure.haarMeasure V
  have : IsProbabilityMeasure κ := ⟨Measure.haarMeasure_self⟩
  obtain ⟨x,hx,he⟩ := rotation_sigma hk hd κ
  refine law_of_spherical_averages hd hN ha μ hi κ (fun k => s*k.val⁻¹)
    (by fun_prop) x hx (ae_of_all _ ?_) (fun T => a T*s⁻¹) ?_ ?_ hα ht
  · intro k y
    rw [← motion_action,(hs _).1,(hs _).2,he,(hk _).mp (K.inv_mem k.property)]
    exact ⟨rfl,rfl⟩
  · intro T hT y
    have h := hs ((s⁻¹).val *ᵥ y)
    rw [motion_action,mul_inv_cancel,show (1 : G d).val = 1 by rfl,one_mulVec] at h
    rw [← motion_action,(hb T hT _).1,(hb T hT _).2.1]
    simp only [forward,backward,← h.1,h.2,sub_neg_eq_add,← sub_eq_add_neg,true_and]
  · intro U hu r hr
    have heq (T : ℝ) (k : K) : (a T*s⁻¹)*(s*k.val⁻¹) = a T*k.val⁻¹ := by simp [mul_assoc]
    change ∀ᶠ T in (atTop : Filter ℝ), r <
      (κ.map (fun k => (π₀ d N) ((a T*s⁻¹)*(s*k.val⁻¹)))).real U
    simp_rw [heq]
    exact rotations_open hp hk hb hd μ hi κ U hu r hr

end SharpDistanceProfilesRationalPointsSpheres
