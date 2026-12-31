/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.GlobalEnergy

/-!
# Centering the global estimate at the identity coset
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
local notation "htg" g:max v:max => rayImage g v (last d)
local notation "dirg" g:max v:max => (WithLp.toLp 2 (fun i : Fin (d+1) => rayImage g v (Fin.castSucc i) / htg g v) : Space d)
local notation "cnt" N:max v:max g:max T:max => ((Set.ncard (Set.ofPred fun w => w ∈ orbit N v ∧ htg g w ≤ T) : ℝ) / T^d)

local notation "num" N:max v:max g:max T:max => (Set.ncard (Set.ofPred fun w => w ∈ orbit N v ∧ htg g w ≤ T) : ℝ)
local notation "rad" g:max => (Subtype.val (g : G d) *ᵥ u₊ d) (last d)

local notation "ct" N:max v:max T:max q:max => num N v (Quotient.out (q : Q d N)) T
local notation "mf" N:max v:max μ:max T:max => (∫ q, ct N v T q ∂μ)

open TopologicalSpace MeasureTheory.Measure
local notation "av" V:max => (Measure.restrict (haarMeasure V) (V : Set (G d)))

local notation "osc" b:max V:max f:max q:max =>
  (∫ a, (f (b a q) - f q)^2 ∂(av V))
local notation "avg" b:max V:max f:max q:max => (∫ a, f (b a q) ∂(av V))
local notation "volRatio" U:max V:max => (Measure.real (haarMeasure U) (V : Set (G d)))

theorem centered_energy (hd : 1 ≤ d) (hN : 1 ≤ N) (μ : Measure (Quotient (cosetRel d N))) [IsProbabilityMeasure μ]
    (hi : ∀ (a : motions d) (E : Set (Quotient (cosetRel d N))),
      MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E)
    {b : G d → Q d N → Q d N} (hc : Continuous (Function.uncurry b))
    (hπ : ∀ g h : G d, b g ((π₀ d N) h) = (π₀ d N) (g*h))
    (he : ∀ g (E : Set (Q d N)), b g ⁻¹' E = pullEvent g E) :
    ∃ (U V : PositiveCompacts (G d)) (C : ℝ), ((∀ k : G d, (∀ z, (k.val *ᵥ z) (last d) = z (last d)) →
    MeasurePreserving (fun a => a*k) (av U) (av U)) ∧
    (∃ b B : ℝ, 0 < b ∧ ∀ᵐ a ∂(av U), rad a ∈ Icc b B)) ∧ ((∀ k : G d, (∀ z, (k.val *ᵥ z) (last d) = z (last d)) →
    MeasurePreserving (fun a => a*k) (av V) (av V)) ∧
    (∃ b B : ℝ, 0 < b ∧ ∀ᵐ a ∂(av V), rad a ∈ Icc b B)) ∧
    ∀ f : Q d N → ℝ, Measurable f → ∀ B : ℝ, (∀ q, |f q| ≤ B) →
      ((∫ q, f q ∂μ) - f ((π₀ d N) 1))^2 ≤
        24*(avg b U f ((π₀ d N) 1) - f ((π₀ d N) 1))^2 +
        C*(∫ q, (avg b V f q - f q)^2 ∂μ) := by
  obtain ⟨U,V,C,hu,hv,h⟩ := global_energy hd hN μ hi hc hπ he
  refine ⟨U,V,C,hu,hv,?_⟩
  intro f hm B hb
  let c := f ((π₀ d N) 1)
  let F := fun q => f q - c
  have hF : Measurable F := hm.sub measurable_const
  have hB (q) : |F q| ≤ B + |c| := (abs_sub _ _).trans (add_le_add (hb _) le_rfl)
  have h' := (average_square μ hF hB).trans (h F hF _ hB)
  have H (W : PositiveCompacts (G d)) (q : Q d N) :
      avg b W F q = avg b W f q - c := by
    have := average_probability W
    have hj : Integrable (fun a => f (b a q)) (av W) :=
      bounded_int (hm.comp (hc.measurable.comp (measurable_id.prodMk measurable_const)))
        fun _ => hb _
    unfold F
    rw [integral_sub hj (integrable_const _)]
    simp
  simp_rw [H] at h'
  unfold F at h'
  rw [integral_sub (bounded_int hm hb) (integrable_const _),integral_const,
    probReal_univ,one_smul] at h'
  simp only [sub_sub_sub_cancel_right] at h'
  exact h'

end SharpDistanceProfilesRationalPointsSpheres
