/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.RotationsOpen
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Uniqueness from equal ball masses

Integrating the incidence relation in both orders compares compact
subsets of an open set with the whole open set.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open Metric TopologicalSpace
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [LocallyCompactSpace X]
  (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [LocallyCompactSpace X] [IsProbabilityMeasure μ] in
theorem ball_slice (hν : ∀ x y r, ν (closedBall x r) = ν (closedBall y r))
    (x : X) (r : ℝ) (F : Set X) (hF : MeasurableSet F) :
    μ.prod ν {z | z.1 ∈ F ∧ dist z.2 z.1 ≤ r} = ν (closedBall x r) * μ F := by
  rw [Measure.prod_apply (show MeasurableSet {z : X × X | z.1 ∈ F ∧ dist z.2 z.1 ≤ r} from ((measurable_fst hF).inter
    (measurableSet_le (measurable_snd.dist measurable_fst) measurable_const)))]
  rw [← setLIntegral_const,← lintegral_indicator hF]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ F
  · rw [indicator_of_mem hy]
    simp only [preimage_ofPred_eq,hy,true_and]
    exact hν y x r
  · simp [hy]

theorem uniform_balls_le (hμ : ∀ x y r, μ (closedBall x r) = μ (closedBall y r))
    (hν : ∀ x y r, ν (closedBall x r) = ν (closedBall y r))
    (U : Set X) (hu : IsOpen U) : μ U ≤ ν U := by
  by_contra! h
  obtain ⟨F,hf,hc,hm⟩ := hu.exists_lt_isCompact h
  obtain ⟨r,hr,hδ⟩ := hc.exists_cthickening_subset_open hu hf
  obtain ⟨x,-,hx⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure
    (show μ univ ≠ 0 by simp)
  have hp := hx (closedBall x r) (by rw [nhdsWithin_univ]; exact closedBall_mem_nhds x hr)
  have H (B : Set X) (hb : MeasurableSet B) :
      μ.prod ν {z | z.2 ∈ B ∧ dist z.2 z.1 ≤ r} = μ (closedBall x r) * ν B := by
    rw [← ball_slice ν μ hμ x r B hb,← Measure.prod_swap (μ := μ) (ν := ν),
      Measure.map_apply measurable_swap (show MeasurableSet {z : X × X | z.1 ∈ B ∧ dist z.2 z.1 ≤ r} from ((measurable_fst hb).inter
        (measurableSet_le (measurable_snd.dist measurable_fst) measurable_const)))]
    congr 1
    ext z
    simp [dist_comm]
  have he : ν (closedBall x r) = μ (closedBall x r) := by
    have e := ball_slice μ ν hν x r univ MeasurableSet.univ
    have e' := H univ MeasurableSet.univ
    simp only [mem_univ,true_and,measure_univ,mul_one] at e e'
    exact e.symm.trans e'
  have he' := ball_slice μ ν hν x r F hc.measurableSet
  rw [he] at he'
  have hl : μ (closedBall x r) * μ F ≤ μ (closedBall x r) * ν U := by
    rw [← he',← H U hu.measurableSet]
    exact measure_mono fun z hz => ⟨hδ (closedBall_subset_cthickening hz.1 r hz.2),hz.2⟩
  exact (not_lt_of_ge hl) ((ENNReal.mul_lt_mul_right hp.ne' (measure_ne_top _ _)) hm)

theorem uniform_balls_eq (hμ : ∀ x y r, μ (closedBall x r) = μ (closedBall y r))
    (hν : ∀ x y r, ν (closedBall x r) = ν (closedBall y r)) : μ = ν :=
  Measure.OuterRegular.ext_isOpen fun U hu =>
    le_antisymm (uniform_balls_le μ ν hμ hν U hu) (uniform_balls_le ν μ hν hμ U hu)

end SharpDistanceProfilesRationalPointsSpheres
