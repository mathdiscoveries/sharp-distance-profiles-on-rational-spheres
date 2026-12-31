/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.TimeNeighborhood
public import SharpDistanceProfilesRationalPointsSpheres.TimeRatio
public import SharpDistanceProfilesRationalPointsSpheres.LightBoost

/-!
# Averaging sets with a fixed amount of contraction

Include a neighborhood of a specified boost to supply the strict
gap in the maximum principle.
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

theorem radial_box (hd : 1 ≤ d) {F : Set (G d)} (hf : IsCompact F) :
    ∃ V : PositiveCompacts (G d), F ⊆ V ∧
      (∀ k : G d, (∀ z, (k.val *ᵥ z) (last d) = z (last d)) →
        MeasurePreserving (fun a => a*k) (av V) (av V)) ∧
      (∃ b B : ℝ, 0 < b ∧ ∀ᵐ a ∂(av V), rad a ∈ Icc b B) ∧
      ∃ E, MeasurableSet E ∧ 0 < (av V).real E ∧ ∀ a ∈ E, rad a ≤ 3/4 := by
  obtain ⟨a,ha⟩ := light_boosts d
  obtain ⟨K,hK,hk⟩ := exists_compact_mem_nhds (a 2)
  obtain ⟨V,hv,hrot⟩ := time_neighborhood hd (hf.union hK)
  refine ⟨V,Subset.trans subset_union_left hv,hrot,?_,?_⟩
  · obtain ⟨x,_,hx⟩ := V.isCompact.exists_isMinOn V.nonempty radial_continuous.continuousOn
    obtain ⟨y,_,hy⟩ := V.isCompact.exists_isMaxOn V.nonempty radial_continuous.continuousOn
    refine ⟨_,rad y,radial_pos x,?_⟩
    filter_upwards [ae_restrict_mem V.isCompact.measurableSet] with g hg
    exact ⟨hx hg,hy hg⟩
  let E := interior K ∩ {g : G d | rad g < 3/4}
  have ho : IsOpen E := isOpen_interior.inter (isOpen_lt radial_continuous continuous_const)
  have hm : a 2 ∈ E := by
    refine ⟨mem_interior_iff_mem_nhds.mpr hk,?_⟩
    obtain ⟨hu,hw,_⟩ := ha 2 (by norm_num) (u₊ d)
    simp [forward,backward,Ne.symm (Fin.castSucc_ne_last _)] at hu hw
    change rad (a 2) < 3/4
    linarith
  refine ⟨E,ho.measurableSet,?_,fun _ h => le_of_lt h.2⟩
  have hs : E ⊆ (V : Set (G d)) := fun _ h => hv (Or.inr (interior_subset h.1))
  have : IsProbabilityMeasure (av V) := ⟨by rw [restrict_apply_univ]; exact haarMeasure_self⟩
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  rw [restrict_apply ho.measurableSet,inter_eq_self_of_subset_left hs]
  exact (ho.measure_pos _ ⟨_,hm⟩).ne'

end SharpDistanceProfilesRationalPointsSpheres
