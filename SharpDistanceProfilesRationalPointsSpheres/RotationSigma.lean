/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.SmallCaps
public import SharpDistanceProfilesRationalPointsSpheres.UniformBalls
public import SharpDistanceProfilesRationalPointsSpheres.RotationMetric

/-!
# Haar rotations give surface probability

The orbit map from the compact rotation subgroup has the same ball
symmetries as normalized surface measure.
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

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1
open Metric TopologicalSpace
variable {K : Subgroup (G d)}
    (hk : ∀ g : G d, g ∈ K ↔ ∀ z, (g.val *ᵥ z) (last d) = z (last d))

open MeasureTheory.Measure
include hk in
theorem rotation_sigma (hd : 1 ≤ d) (κ : Measure K) [IsProbabilityMeasure κ]
    [κ.IsMulLeftInvariant] :
    ∃ x : K → Sphere d, MeasurePreserving x κ (sigma d) ∧
      ∀ k y, ((k.val⁻¹).val *ᵥ y) (axis d) =
        ∑ i : Fin (d+1), y i.castSucc * (x k).val i := by
  obtain ⟨x,hx,hval,hrow⟩ := rotation_image hk
  have : IsProbabilityMeasure (κ.map x) :=
    (Measure.isProbabilityMeasure_map_iff hx.measurable.aemeasurable).mpr inferInstance
  have := sigma_probability d
  refine ⟨x,⟨hx.measurable,uniform_balls_eq _ _ ?_ ?_⟩,hrow⟩
  · have : MeasurableMul₂ K :=
      ⟨((measurable_subtype_coe.comp measurable_fst).mul
        (measurable_subtype_coe.comp measurable_snd)).subtype_mk⟩
    intro y z r
    obtain ⟨k,rfl⟩ := image_onto hk hd x hrow y
    obtain ⟨l,rfl⟩ := image_onto hk hd x hrow z
    rw [Measure.map_apply hx.measurable measurableSet_closedBall,
      Measure.map_apply hx.measurable measurableSet_closedBall,
      ← measure_preimage_mul κ (l*k⁻¹) (x ⁻¹' closedBall (x l) r)]
    congr 1
    ext m
    have he := image_isometric hk x hval (l*k⁻¹) m k
    rw [inv_mul_cancel_right] at he
    simp only [mem_preimage,mem_closedBall,he]
  · intro y z r
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    exact equal_sphere_caps y z r

end SharpDistanceProfilesRationalPointsSpheres
