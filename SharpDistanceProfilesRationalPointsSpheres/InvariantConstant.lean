/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.RegularAction
public import SharpDistanceProfilesRationalPointsSpheres.Unimodular

/-!
# Invariant functions on the quotient

Fubini gives a conull family of starting points. Two such points have
the same value by right translation of a conull subset of the group.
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

open scoped RealInnerProductSpace
local notation "L₂" μ:max => Lp ℝ 2 μ

theorem transitive_constant {H X : Type} [Group H] [MeasurableSpace H] [MeasurableMul H]
    [MeasurableSpace X] (ν : Measure H) [SFinite ν] [NeZero ν] [ν.IsMulRightInvariant]
    (μ : Measure X) [IsProbabilityMeasure μ] (b : H → X → X)
    (bc : Measurable (Function.uncurry b))
    (be : ∀ q r, ∃ k, ∀ g, b (g*k) q = b g r)
    (v : X → ℝ) (hm : Measurable v) (hv : ∀ g, ∀ᵐ q ∂μ, v (b g q) = v q) :
    ∃ c : ℝ, ∀ᵐ q ∂μ, v q = c := by
  have h : ∀ᵐ q ∂μ, ∀ᵐ g ∂ν, v (b g q) = v q := by
    exact (Measure.ae_ae_comm (μ := ν) (ν := μ) (p := fun g q => v (b g q) = v q)
      (measurableSet_eq_fun (hm.comp bc) (hm.comp measurable_snd))).mp
      (Eventually.of_forall hv)
  obtain ⟨q,hq⟩ := h.exists
  refine ⟨v q,?_⟩
  filter_upwards [h] with r hr
  obtain ⟨k,he⟩ := be q r
  have ht : ∀ᵐ g ∂ν, v (b (g*k) q) = v q :=
    (measurePreserving_mul_right ν k).quasiMeasurePreserving.ae hq
  obtain ⟨g,hg,hg'⟩ := (hr.and ht).exists
  rw [he,hg] at hg'
  exact hg'

set_option maxHeartbeats 900000 in
theorem invariant_constant (hd : 1 ≤ d) (μ : Measure (Q d N)) [IsProbabilityMeasure μ]
    (b : G d → Q d N → Q d N) (bc : Continuous (Function.uncurry b))
    (be : ∀ g h : G d, b g ((π₀ d N) h) = (π₀ d N) (g*h))
    (v : L₂ μ) (hv : ∀ g, ∀ᵐ q ∂μ, v (b g q) = v q) :
    ∃ c : ℝ, ∀ᵐ q ∂μ, v q = c := by
  let ν : Measure (G d) := Measure.haar
  have := motion_unimodular hd ν
  refine transitive_constant ν μ b bc.measurable ?_ v (Lp.stronglyMeasurable v).measurable hv
  intro q r
  refine ⟨r.out*q.out⁻¹,fun g => ?_⟩
  have hq' (x : G d) (y : Q d N) : b x y = (π₀ d N) (x*y.out) :=
    (congrArg (b x) (Quotient.out_eq y)).symm.trans (be x y.out)
  simp only [hq',mul_assoc,inv_mul_cancel,mul_one]

end SharpDistanceProfilesRationalPointsSpheres
