/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.ConjugateLimit
public import SharpDistanceProfilesRationalPointsSpheres.ProductDensity
public import Mathlib.Tactic.Group

/-!
# Thickening the rotation average

For a compact part of an open set, continuity gives one neighborhood
that works at all its points. Restrict Haar measure on the stabilizer
to a compact neighborhood chosen using the conjugation limit.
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
variable {P K : Subgroup (G d)}
    (hp : ∀ g : G d, g ∈ P ↔ ∃ c : ℝ, g.val *ᵥ u₊ d = c • u₊ d)
    (hk : ∀ g : G d, g ∈ K ↔ ∀ z, (g.val *ᵥ z) (last d) = z (last d))

variable {a : ℝ → G d} (ha : ∀ T : ℝ, 0 < T → ∀ x : Vec d,
      forward ((a T).val *ᵥ x) = forward x / T ∧
      backward ((a T).val *ᵥ x) = T * backward x ∧
      ∀ i : Fin d, ((a T).val *ᵥ x) (trn i) = x (trn i))

include hp ha in
theorem rotation_tube [LocallyCompactSpace P] (μ : Measure (Q d N))
    [IsProbabilityMeasure μ] (U : Set (Q d N)) (hu : IsOpen U)
    {r : ℝ} (hr : r < μ.real U) (hr' : 0 ≤ r) :
    ∃ F : Set (Q d N), MeasurableSet F ∧ r < μ.real F ∧
      ∃ V : PositiveCompacts P, ∀ᶠ t in (atTop : Filter ℝ),
        ∀ p ∈ V, ∀ k : G d, (π₀ d N) (a t * (p.val*k)) ∈ F →
          (π₀ d N) (a t * k) ∈ U := by
  have hr'' : ENNReal.ofReal r < μ U :=
    (ENNReal.ofReal_lt_iff_lt_toReal hr' (measure_ne_top _ _)).mpr hr
  obtain ⟨F,hf,hc,hm⟩ := hu.exists_lt_isCompact hr''
  refine ⟨F,hc.measurableSet,(ENNReal.ofReal_lt_iff_lt_toReal hr'
    (measure_ne_top _ _)).mp hm,?_⟩
  obtain ⟨b,bc,be,_⟩ := quotient_action d N
  have h : ({1} : Set (G d)) ×ˢ F ⊆ Function.uncurry b ⁻¹' U := by
    rintro ⟨g,q⟩ ⟨hg,hq⟩
    change g = 1 at hg
    change b g q ∈ U
    induction q using Quotient.inductionOn with
    | _ x => rw [be,hg,one_mul]; exact hf hq
  obtain ⟨W,Z,hw,_,hw',hz,he⟩ := generalized_tube_lemma isCompact_singleton hc
    (hu.preimage bc) h
  have ht := (conjugate_limit hp ha).inv
  rw [inv_one] at ht
  obtain ⟨f,hf',l,hl,hfl⟩ := eventually_prod_iff.mp
    (ht.eventually (hw.mem_nhds (hw' (mem_singleton 1))))
  obtain ⟨V,hv,hv',hvs⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hf')
  refine ⟨⟨⟨V,hv⟩,⟨1,hv'⟩⟩,?_⟩
  filter_upwards [hl] with t hlt
  intro p hpt k hkt
  have hmem := hfl (interior_subset (hvs hpt)) hlt
  have e : b (a t * p.val * (a t)⁻¹)⁻¹ ((π₀ d N) (a t * (p.val*k))) ∈ U :=
    he (show ((a t * p.val * (a t)⁻¹)⁻¹,(π₀ d N) (a t * (p.val*k))) ∈ W ×ˢ Z
      from ⟨hmem,hz hkt⟩)
  rw [be,show (a t * p.val * (a t)⁻¹)⁻¹ * (a t * (p.val*k)) = a t*k by group] at e
  exact e

end SharpDistanceProfilesRationalPointsSpheres
