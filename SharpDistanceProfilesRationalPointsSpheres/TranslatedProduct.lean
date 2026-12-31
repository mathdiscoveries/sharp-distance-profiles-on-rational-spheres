/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.TranslatedCaps
public import SharpDistanceProfilesRationalPointsSpheres.TranslatedOpen

/-!
# Limiting counts for a transformed orbit

Use the same caps and the same moving test with a translated initial point.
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

open TopologicalSpace

theorem translated_product (g₀ : G d) (hd : 1 ≤ d) (μ : Measure (Quotient (cosetRel d N))) [IsProbabilityMeasure μ]
    (hi : ∀ (a : motions d) (E : Set (Quotient (cosetRel d N))),
      MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E)
    (v : primitive d) :
    ∃ c : ℝ, Tendsto (fun T => cnt N v g₀ T *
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
  let f (T : ℝ) (k : K) := (π₀ d N) (a T*(k.val⁻¹*g₀))
  have hm (T) : Measurable (f T) :=
    (coset_map d N).continuous.measurable.comp (by fun_prop)
  obtain ⟨c,hc⟩ := orbit_hit_limit hd μ hi v (1/4) (fun T => κ.map (f T))
    (translated_open hp hk hb g₀ hd μ hi κ)
    (Eventually.of_forall fun T => (Measure.isProbabilityMeasure_map_iff
      (hm T).aemeasurable).mpr inferInstance)
  refine ⟨c,hc.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [← translated_cap_count g₀ N v hT le_rfl]
  have hd' : MeasurableSet {z : Sphere d | ∃ w ∈ orbit N v, htg g₀ w ≤ T ∧
      dist z.val (dirg g₀ w) ≤ (1/4)/T} := by
    simp_rw [ofPred_exists]
    apply MeasurableSet.iUnion
    intro w
    by_cases h : w ∈ orbit N v ∧ htg g₀ w ≤ T
    · simp only [h.1,h.2,true_and]
      exact measurableSet_le (continuous_subtype_val.dist continuous_const).measurable measurable_const
    · simp [← and_assoc,h]
  rw [measureReal_def,measureReal_def,← hx.map_eq,Measure.map_apply hx.measurable hd',
    Measure.map_apply (hm T) (orbit_hit_measurable N v (moving_measurable d 0 (1/4) T))]
  congr 2
  ext k
  apply translated_cap_hit g₀ N v hT (by norm_num) (x k) (a T*(k.val⁻¹*g₀))
  intro w
  dsimp only
  have m := motion_action (a T) (k.val⁻¹*g₀) (fun i => (w.val i : ℝ))
  unfold rayImage
  rw [← m,← motion_action,(hb T hT _).1,(hb T hT _).2.1]
  unfold forward backward
  rw [he,(hk _).mp (K.inv_mem k.property)]
  have e := translated_cross g₀ (x k) w
  unfold rayImage at e
  rw [e]
  constructor <;> field_simp <;> ring

end SharpDistanceProfilesRationalPointsSpheres
