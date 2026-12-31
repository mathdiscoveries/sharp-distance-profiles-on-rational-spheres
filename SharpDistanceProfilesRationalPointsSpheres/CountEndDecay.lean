/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.CountLog
public import SharpDistanceProfilesRationalPointsSpheres.EndDecay

/-! The compact averages of integrated counts have vanishing error as both endpoints grow. -/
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

local notation "Z" N:max v:max t:max q:max => (ct N v (Real.exp t) q / (Real.exp t)^d)
local notation "W" N:max v:max T:max S:max => (fun q : Q d N => ∫ t in T..S, Z N v t q)

theorem count_end_decay (hd : 1 ≤ d) (hN : 1 ≤ N) (μ : Measure (Quotient (cosetRel d N))) [IsProbabilityMeasure μ]
    (hi : ∀ (a : motions d) (E : Set (Quotient (cosetRel d N))),
      MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E)
    {b : G d → Q d N → Q d N} (hc : Continuous (Function.uncurry b))
    (hπ : ∀ g h : G d, b g ((π₀ d N) h) = (π₀ d N) (g*h))
    (v : primitive d) (V : PositiveCompacts (G d)) (hV : ((∀ k : G d, (∀ z, (k.val *ᵥ z) (last d) = z (last d)) →
    MeasurePreserving (fun a => a*k) (av V) (av V)) ∧
    (∃ b B : ℝ, 0 < b ∧ ∀ᵐ a ∂(av V), rad a ∈ Icc b B))) :
    (∀ q, Tendsto (fun p : ℝ × ℝ => avg b V (W N v (p.1) (p.2)) q - (W N v (p.1) (p.2)) q)
      ((atTop : Filter ℝ) ×ˢ (atTop : Filter ℝ)) (𝓝 0)) ∧
    Tendsto (fun p : ℝ × ℝ =>
      ∫ q, (avg b V (W N v (p.1) (p.2)) q - (W N v (p.1) (p.2)) q)^2 ∂μ) ((atTop : Filter ℝ) ×ˢ (atTop : Filter ℝ)) (𝓝 0) := by
  have := average_probability V
  obtain ⟨hm,hb⟩ := count_log hd N v
  obtain ⟨B,hp,hB⟩ := translated_bound hd N v
  obtain ⟨hk,l,u,hl,hu⟩ := hV
  have hu' : 0 < u := by obtain ⟨a,ha⟩ := hu.exists; exact (radial_pos a).trans_le ha.2
  refine end_decay hm hb (av V) hc.measurable
    radial_continuous.measurable.log ((radial_continuous.measurable.pow_const d).inv)
    (R := |Real.log l| + |Real.log u|) (K := (l^d)⁻¹) ?_ ?_
    (count_mean_value hd v hπ V ⟨hk,l,u,hl,hu⟩) μ ?_ hp ?_
  · filter_upwards [hu] with a ha
    constructor
    · rw [abs_le]
      constructor <;> linarith [Real.log_le_log hl ha.1,Real.log_le_log (radial_pos a) ha.2,
        abs_nonneg (Real.log l),abs_nonneg (Real.log u),le_abs_self (Real.log u),
        neg_le_abs (Real.log l)]
    change |(rad a ^ d)⁻¹| ≤ _
    rw [abs_of_pos (inv_pos.mpr (pow_pos (radial_pos a) _))]
    exact (inv_le_inv₀ (pow_pos (radial_pos a) _) (pow_pos hl d)).mpr
      (pow_le_pow_left₀ hl.le ha.1 _)
  · obtain ⟨c,hc',ht⟩ := mean_limit hd hN μ v
    have m : Measurable (fun T => mf N v μ T) :=
      (count_borel N v).stronglyMeasurable.integral_prod_right'.measurable
    exact dilation_power (av V) radial_continuous.measurable radial_pos hl hu m
      (fun T hT => mean_stationary hd μ hi _ hk hl (hu.mono fun _ h => h.1) v hT) hc' ht
  · intro q
    obtain ⟨c,hc'⟩ := translated_limit hd hN v q.out
    exact ⟨c,hc'.comp Real.tendsto_exp_atTop⟩
  filter_upwards [Real.tendsto_exp_atTop.eventually hB] with t ht
  intro q
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ Z N v t q)]
  exact ht q.out

end SharpDistanceProfilesRationalPointsSpheres
