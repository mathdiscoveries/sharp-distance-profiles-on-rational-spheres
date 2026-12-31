/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.MixingDensity
public import SharpDistanceProfilesRationalPointsSpheres.Mixing

/-!
# Projection of Haar measure and mixing

A quotient null set has Haar-null inverse image. This allows averaging
the diagonal translates against any probability on the group that is
absolutely continuous with respect to Haar measure.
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

theorem haar_projection (hd : 1 ≤ d) (μ : Measure (Quotient (cosetRel d N))) [IsProbabilityMeasure μ]
    (hi : ∀ (a : motions d) (E : Set (Quotient (cosetRel d N))),
      MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E) :
    (Measure.haar : Measure (G d)).map (π₀ d N) ≪ μ := by
  let ν := (Measure.haar : Measure (G d))
  have := motion_unimodular hd ν
  obtain ⟨b,bc,be,bp⟩ := quotient_action d N
  refine Measure.AbsolutelyContinuous.mk fun E he hn => ?_
  have h : ∀ᵐ q ∂μ, ∀ᵐ g ∂ν, b g q ∉ E := by
    apply (Measure.ae_ae_comm (μ := ν) (ν := μ) (p := fun g q => b g q ∉ E)
      (bc.measurable he.compl)).mp
    refine ae_of_all _ fun g => ?_
    rw [ae_iff]
    simp only [not_not]
    change μ (b g ⁻¹' E) = 0
    rw [bp,(hi _ _ he).2,hn]
  obtain ⟨q,hq⟩ := h.exists
  induction q using Quotient.inductionOn with
  | _ x =>
    rw [Measure.map_apply (coset_map d N).continuous.measurable he]
    change ν _ = 0
    rw [← measure_preimage_mul_right ν x]
    rw [ae_iff] at hq
    simp only [not_not,be] at hq
    exact hq

theorem haar_mixing (hd : 1 ≤ d) (μ : Measure (Quotient (cosetRel d N))) [IsProbabilityMeasure μ]
    (hi : ∀ (a : motions d) (E : Set (Quotient (cosetRel d N))),
      MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E)
    {a : ℝ → G d} (ha : ∀ T : ℝ, 0 < T → ∀ x : Vec d,
      forward ((a T).val *ᵥ x) = forward x / T ∧
      backward ((a T).val *ᵥ x) = T * backward x ∧
      ∀ i : Fin d, ((a T).val *ᵥ x) (trn i) = x (trn i))
    (κ : Measure (G d)) [IsProbabilityMeasure κ] (hk : κ ≪ Measure.haar)
    {F : Set (Q d N)} (hF : MeasurableSet F) :
    Tendsto (fun t => (κ.map (fun g => (π₀ d N) (a t*g))).real F) atTop (𝓝 (μ.real F)) := by
  have hp := (coset_map d N).continuous.measurable
  have hh := (hk.map hp).trans (haar_projection hd μ hi)
  have := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable (μ := κ)).mpr inferInstance
  refine (mixing_density μ _ hh (fun t => pullEvent (a t) F)
    (fun E hE => quotient_mixing hd μ hi ha hE hF)).congr fun t => ?_
  rw [measureReal_def,measureReal_def,Measure.map_apply hp (hi _ _ hF).1,
    Measure.map_apply (show Measurable (fun g => (π₀ d N) (a t*g)) from hp.comp (measurable_const_mul (a t))) hF]
  exact congrArg ENNReal.toReal (congrArg κ (Set.ext fun g => left_pull (a t) g F))

end SharpDistanceProfilesRationalPointsSpheres
