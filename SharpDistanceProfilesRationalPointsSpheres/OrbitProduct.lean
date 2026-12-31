/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.OrbitDisjoint

/-!
# Convergence of cap probabilities for a single orbit

Measure the moving test using boosted rotations. The small disjoint
caps give a direct product of a normalized count and scaled area.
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
open TopologicalSpace

theorem orbit_product (hd : 1 ≤ d) (μ : Measure (Quotient (cosetRel d N))) [IsProbabilityMeasure μ]
    (hi : ∀ (a : motions d) (E : Set (Quotient (cosetRel d N))),
      MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E)
    (v : primitive d) :
    ∃ c : ℝ, Tendsto (fun T => scaledCount (orbit N v) T *
      (T^d * (sigma d).real {x | dist x.val (direction v) ≤ (1/4)/T})) atTop (𝓝 c) := by
  obtain ⟨P,hP,hp⟩ := light_subgroup d
  obtain ⟨K,hK,hk⟩ := rotation_subgroup d
  obtain ⟨a,hb⟩ := light_boosts d
  obtain ⟨s,hs⟩ := flip_axis hd
  have : BorelSpace K := inferInstanceAs (BorelSpace (Subtype (· ∈ K)))
  let V : PositiveCompacts K := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  let κ := Measure.haarMeasure V
  have : IsProbabilityMeasure κ := ⟨Measure.haarMeasure_self⟩
  obtain ⟨x,hx,he⟩ := rotation_sigma hk hd κ
  let f (T : ℝ) (k : K) := (π₀ d N) (a T*k.val⁻¹)
  have hm (T) : Measurable (f T) :=
    (coset_map d N).continuous.measurable.comp (by fun_prop)
  obtain ⟨c,hc⟩ := orbit_hit_limit hd μ hi v (1/4) (fun T => κ.map (f T))
    (rotations_open hp hk hb hd μ hi κ)
    (Eventually.of_forall fun T => (Measure.isProbabilityMeasure_map_iff
      (hm T).aemeasurable).mpr inferInstance)
  refine ⟨c,hc.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [← orbit_cap_count N v hT le_rfl]
  have hd' : MeasurableSet {z : Sphere d | ∃ w ∈ orbit N v, height w ≤ T ∧
      dist z.val (direction w) ≤ (1/4)/T} := by
    simp_rw [ofPred_exists]
    apply MeasurableSet.iUnion
    intro w
    by_cases h : w ∈ orbit N v ∧ height w ≤ T
    · simp only [h.1,h.2,true_and]
      exact measurableSet_le (continuous_subtype_val.dist continuous_const).measurable measurable_const
    · simp [← and_assoc,h]
  rw [measureReal_def,measureReal_def,← hx.map_eq,Measure.map_apply hx.measurable hd',
    Measure.map_apply (hm T) (orbit_hit_measurable N v (moving_measurable d 0 (1/4) T))]
  congr 2
  ext k
  apply orbit_cap_hit N v hT (by norm_num) (x k) (a T*k.val⁻¹)
  rw [show a T*k.val⁻¹ = (a T*s⁻¹)*(s*k.val⁻¹) by simp [mul_assoc]]
  apply rotating_chord hT (a T*s⁻¹) (s*k.val⁻¹)
  · intro y
    have h := hs ((s⁻¹).val *ᵥ y)
    rw [motion_action,mul_inv_cancel,show (1 : G d).val = 1 by rfl,one_mulVec] at h
    rw [← motion_action,(hb T hT _).1,(hb T hT _).2.1]
    simp only [forward,backward,← h.1,h.2,sub_neg_eq_add,← sub_eq_add_neg,true_and]
  · intro y
    rw [← motion_action,(hs _).1,(hs _).2,he,(hk _).mp (K.inv_mem k.property)]
    exact ⟨rfl,rfl⟩

end SharpDistanceProfilesRationalPointsSpheres
