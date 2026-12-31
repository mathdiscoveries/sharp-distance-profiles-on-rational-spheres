/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.RadialBox
public import SharpDistanceProfilesRationalPointsSpheres.DilationExact
public import SharpDistanceProfilesRationalPointsSpheres.MeanLimit
public import SharpDistanceProfilesRationalPointsSpheres.MeanStationary

/-!
# Exact integration of a translated orbit count

Invariance and rigidity upgrade the asymptotic formula for the mean
to an identity at each positive cutoff.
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

theorem exact_count_mean (hd : 1 ≤ d) (hN : 1 ≤ N) (μ : Measure (Quotient (cosetRel d N))) [IsProbabilityMeasure μ]
    (hi : ∀ (a : motions d) (E : Set (Quotient (cosetRel d N))),
      MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E) (v : primitive d) :
    ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, 0 < T → mf N v μ T = c * T^d := by
  obtain ⟨V,_,hk,⟨b,B,hb,hr⟩,hu⟩ := radial_box hd (isCompact_empty (X := G d))
  have : IsProbabilityMeasure (av V) := ⟨by rw [restrict_apply_univ]; exact haarMeasure_self⟩
  obtain ⟨c,hp,hc⟩ := mean_limit hd hN μ v
  have hm : Measurable (fun T => mf N v μ T) :=
    (count_borel N v).stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨c,hp,dilation_exact hd (av V) radial_continuous.measurable radial_pos
    hb hr hm (fun T hT => mean_stationary hd μ hi _ hk hb (hr.mono fun _ h => h.1) v hT)
    hp hc (count_vanish hd μ v) ?_ hu⟩
  intro R
  obtain ⟨D,hD⟩ := count_bounded hd N v R
  refine ⟨D,fun T hT => (norm_integral_le_integral_norm _).trans ?_⟩
  simpa using integral_mono (count_integrable hd μ v T).norm
    (integrable_const D) (hD T hT)

end SharpDistanceProfilesRationalPointsSpheres
