/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.RadialBox

/-!
# Comparing motion averages on nested compact sets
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

theorem average_probability (V : PositiveCompacts (G d)) :
    IsProbabilityMeasure (av V) := ⟨by rw [restrict_apply_univ]; exact haarMeasure_self⟩

theorem average_shift (hd : 1 ≤ d) (U V : PositiveCompacts (G d)) (g : G d)
    (h : ∀ a ∈ U, a*g ∈ V) {F : G d → ℝ} (hf : Integrable F (av V))
    (hn : ∀ a, 0 ≤ F a) :
    (∫ a, F (a*g) ∂(av U)) ≤ (haarMeasure U).real V * ∫ a, F a ∂(av V) := by
  let η := haarMeasure U
  have := motion_unimodular hd η
  have hg : MeasurePreserving (fun a => a*g) η η :=
    ⟨measurable_mul_const _,map_mul_right_eq_self _ _⟩
  have hm : η.restrict V = η V • (av V) := by
    conv_lhs => rw [haarMeasure_unique η V]
    rw [restrict_smul]
  have hi : IntegrableOn F V η := by
    rw [IntegrableOn,hm]
    exact hf.smul_measure V.isCompact.measure_lt_top.ne
  have ht : IntegrableOn (fun a => F (a*g)) ((fun a => a*g) ⁻¹' (V : Set (G d))) η :=
    (hg.restrict_preimage V.isCompact.measurableSet).integrable_comp_of_integrable hi
  refine (setIntegral_mono_set ht (ae_of_all _ fun _ => hn _) (ae_of_all _ h)).trans_eq ?_
  rw [hg.setIntegral_preimage_emb (Homeomorph.mulRight g).measurableEmbedding _ _,
    hm,integral_smul_measure]
  rfl

end SharpDistanceProfilesRationalPointsSpheres
