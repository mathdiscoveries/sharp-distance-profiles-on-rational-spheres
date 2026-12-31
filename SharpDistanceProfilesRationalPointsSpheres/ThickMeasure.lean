/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.TimeFrames
public import SharpDistanceProfilesRationalPointsSpheres.TimeBox
public import SharpDistanceProfilesRationalPointsSpheres.SharpPoint

/-!
# Finite measure outside the short-ray region

A lower bound for the time coordinates of primitive rays supplies a
bounded integral frame and hence representatives in a compact box.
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

local notation "allClass" d:max N:max => (univ : Set (Ix d → ZMod N))

theorem thick_measure (hd : 1 ≤ d) (hN : 1 ≤ N) (μ : Measure (G d)) [μ.IsHaarMeasure]
    (ν : Measure (Q d N))
    (hc : ∀ E : Set (Q d N), MeasurableSet E → ∀ T : Set (G d), MeasurableSet T →
        E ⊆ (π₀ d N) '' T → ν E ≤ μ T)
    {r : ℝ} (hr : 0 < r) :
    ν (rayEvent (allClass d N) {y | y (last d) < r})ᶜ < ∞ := by
  obtain ⟨u,_⟩ := transverse_pole hd
  let a := min (r/2) (1 / ((d : ℝ)+3))
  have ha : 0 < a := by unfold a; positivity
  have ha' : (d+2 : ℝ)*a < 1 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
    rw [← mul_div_assoc,mul_one]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have ha1 : a < 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨B,hB,h⟩ := bounded_frame (d+2) ha
  let X := {g : G d // ∀ z : Ix d → ℤ, z ≠ 0 → ∃ i, a ≤ |(g.val *ᵥ fun k => (z k : ℝ)) i|}
  choose M hm hb using fun g : X => h g.val.val (form_det g.val.property.2.1) g.property
  obtain ⟨C,_,hC⟩ := framed_time (fun g : X => g.val.val) M hN u hB
    (fun g => g.val.property.2.1) hm hb
  have hk : IsCompact {g : G d | ∀ i j, g.val i j ∈ Icc (-C) C} :=
    (motions_closed d).isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc.matrix
  refine lt_of_le_of_lt (hc _ (ray_event_measurable _ (measurableSet_lt
    (measurable_pi_apply _) measurable_const)).compl _ hk.measurableSet ?_) hk.measure_lt_top
  intro q
  induction q using Quotient.inductionOn with
  | _ g =>
    intro hq
    have hs : ∀ z : Ix d → ℤ, z ≠ 0 → ∃ i, a ≤ |(g.val *ᵥ fun k => (z k : ℝ)) i| := by
      by_contra h'
      obtain ⟨v,hv⟩ := small_primitive g.property.2.1 ha' ha1 h'
      apply hq
      refine (ray_event_mk _ _).mpr ⟨v,mem_univ _,?_⟩
      exact lt_of_le_of_lt ((le_abs_self _).trans (hv (last d)))
        ((min_le_left _ _).trans_lt (half_lt_self hr))
    obtain ⟨b,hb',hbc⟩ := hC ⟨g,hs⟩
    refine ⟨g * (⟨b,hb'.1⟩ : G d),?_,coset_mul hb' g⟩
    intro i j
    exact abs_le.mp ((motion_entries _ i j).trans ((le_abs_self _).trans hbc))
end SharpDistanceProfilesRationalPointsSpheres
