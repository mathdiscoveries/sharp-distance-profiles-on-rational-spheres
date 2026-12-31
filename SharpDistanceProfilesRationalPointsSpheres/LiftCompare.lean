/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.LocalCoset

/-!
# Comparing lifts of sets in the quotient

Cut an injective lift into pieces according to the right translate
that puts the piece inside the second lift.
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

theorem lift_compare (μ : Measure (G d)) [μ.IsMulRightInvariant]
    {S T : Set (G d)} (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hi : InjOn (π₀ d N) S) (hc : (π₀ d N) '' S ⊆ (π₀ d N) '' T) : μ S ≤ μ T := by
  let B := {b : G d | b.val ∈ gamma d N}
  have : Countable B := gamma_countable d N
  let P := fun b : B => (· * b.val⁻¹) ⁻¹' S ∩ T
  have hm : ∀ b, MeasurableSet (P b) := fun b => (measurable_mul_const _ hs).inter ht
  have he (b : B) (x : G d) : (π₀ d N) (x*b.val⁻¹) = (π₀ d N) x := by
    have h : (π₀ d N) ((x*b.val⁻¹)*b.val) = (π₀ d N) (x*b.val⁻¹) :=
      coset_mul b.property _
    rwa [inv_mul_cancel_right,eq_comm] at h
  have hd : Pairwise (fun b c => Disjoint (P b) (P c)) := by
    intro b c h
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hh : x*b.val⁻¹ = x*c.val⁻¹ := hi hx.1 hy.1 ((he b x).trans (he c x).symm)
    exact h (Subtype.ext (inv_injective (mul_left_cancel hh)))
  have hsub : S ⊆ ⋃ b : B, (· * b.val) ⁻¹' P b := by
    intro x hx
    obtain ⟨y,hy,he'⟩ := hc ⟨x,hx,rfl⟩
    let b : B := ⟨x⁻¹*y,quotient_equal.mp he'.symm⟩
    refine mem_iUnion.mpr ⟨b,?_,?_⟩
    · change x * b.val * b.val⁻¹ ∈ S
      simpa using hx
    · change x * (x⁻¹*y) ∈ T
      simpa using hy
  calc
    μ S ≤ _ := measure_mono hsub
    _ ≤ ∑' b : B, μ ((· * b.val) ⁻¹' P b) := measure_iUnion_le _
    _ = μ (⋃ b, P b) := by simp only [measure_preimage_mul_right,measure_iUnion hd hm]
    _ ≤ μ T := measure_mono (iUnion_subset fun _ => inter_subset_right)
end SharpDistanceProfilesRationalPointsSpheres
