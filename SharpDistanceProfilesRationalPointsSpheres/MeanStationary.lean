/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.AveragedCount
public import SharpDistanceProfilesRationalPointsSpheres.CountMean
public import SharpDistanceProfilesRationalPointsSpheres.QuotientAction

/-!
# Motion invariance of the mean count

Fubini transfers the rotation average to the invariant measure.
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

theorem action_preserves (μ : Measure (Quotient (cosetRel d N))) [IsProbabilityMeasure μ]
    (hi : ∀ (a : motions d) (E : Set (Quotient (cosetRel d N))),
      MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E)
    {b : G d → Q d N → Q d N} (hc : Continuous (Function.uncurry b))
    (he : ∀ g (E : Set (Q d N)), b g ⁻¹' E = pullEvent g E) (a : G d) :
    MeasurePreserving (b a) μ μ := by
  have hm : Measurable (b a) := hc.measurable.comp (measurable_const.prodMk measurable_id)
  refine ⟨hm,Measure.ext fun E h => ?_⟩
  rw [Measure.map_apply hm h,he,(hi a _ h).2]

theorem transfer_average {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : Y → X → X) (hf : Measurable (Function.uncurry f))
    (hp : ∀ a, MeasurePreserving (f a) μ μ)
    (F : ℝ → X → ℝ) (hm : Measurable (Function.uncurry F))
    (hb : ∀ T, ∃ B, ∀ t ≤ T, ∀ x, ‖F t x‖ ≤ B)
    (t : ℝ) (r : Y → ℝ) (hr : Measurable r) (h : ∃ R, ∀ᵐ y ∂ν, r y ≤ R)
    (he : ∀ x, (∫ y, F t (f y x) ∂ν) = ∫ y, F (r y) x ∂ν) :
    (∫ x, F t x ∂μ) = ∫ y, ∫ x, F (r y) x ∂μ ∂ν := by
  obtain ⟨R,hR⟩ := h
  obtain ⟨B,hB⟩ := hb t
  obtain ⟨C,hC⟩ := hb R
  have hmt : Measurable (F t) := hm.comp (measurable_const.prodMk measurable_id)
  have h₁ : Integrable (Function.uncurry fun y x => F t (f y x)) (ν.prod μ) :=
    (integrable_const B).mono' (hmt.comp hf).aestronglyMeasurable
      (ae_of_all _ fun _ => hB _ le_rfl _)
  have h₂ : Integrable (Function.uncurry fun y x => F (r y) x) (ν.prod μ) :=
    (integrable_const C).mono' (hm.comp ((hr.comp measurable_fst).prodMk
      measurable_snd)).aestronglyMeasurable
        ((Measure.quasiMeasurePreserving_fst.ae hR).mono fun _ hv => hC _ hv _)
  rw [integral_integral_swap h₂]
  simp_rw [← he]
  rw [← integral_integral_swap h₁]
  have e (y : Y) : (∫ x, F t (f y x) ∂μ) = ∫ x, F t x ∂μ := by
    have m := integral_map (hp y).measurable.aemeasurable
      (hmt.aestronglyMeasurable (μ := μ.map (f y)))
    rw [(hp y).map_eq] at m
    exact m.symm
  simp [e]
  
theorem mean_stationary (hd : 1 ≤ d) (μ : Measure (Quotient (cosetRel d N))) [IsProbabilityMeasure μ]
    (hi : ∀ (a : motions d) (E : Set (Quotient (cosetRel d N))),
      MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E)
    (ν: Measure (G d)) [IsProbabilityMeasure ν]
    (hk : ∀ k : G d, (∀ z, (k.val *ᵥ z) (last d) = z (last d)) →
      MeasurePreserving (fun a => a*k) ν ν)
    {b : ℝ} (hb : 0 < b) (hr : ∀ᵐ a ∂ν, b ≤ rad a)
    (v : primitive d) {T : ℝ} (hT : 0 < T) :
    mf N v μ T = ∫ a, mf N v μ (T/rad a) ∂ν := by
  obtain ⟨f,hf,hπ,he⟩ := quotient_action d N
  refine transfer_average μ ν f hf.measurable (action_preserves μ hi hf he)
    (fun t q => ct N v t q) (count_borel N v) (count_bounded hd N v)
    T (fun a => T/rad a) (measurable_const.div radial_continuous.measurable)
    ⟨T/b,hr.mono fun a h => div_le_div_of_nonneg_left hT.le hb h⟩ ?_
  intro q
  refine Eq.trans ?_ (averaged_count ν hk hb hr hd N v q.out hT)
  apply integral_congr_ae
  refine ae_of_all _ fun a => congrArg (Nat.cast : ℕ → ℝ) (translated_congr ?_ v T)
  rw [Quotient.out_eq,← hπ,Quotient.out_eq]

end SharpDistanceProfilesRationalPointsSpheres
