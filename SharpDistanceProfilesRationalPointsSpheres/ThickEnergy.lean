/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.AverageEnergy
public import SharpDistanceProfilesRationalPointsSpheres.CommonAverage

/-!
# From motion averages to a bound on the thick part

Use the same smaller averaging set for every representative and
absorb all its translates into the larger set.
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

theorem thick_energy (hd : 1 ≤ d) (μ : Measure (Quotient (cosetRel d N))) [IsProbabilityMeasure μ]
    (hi : ∀ (a : motions d) (E : Set (Quotient (cosetRel d N))),
      MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E)
    {b : G d → Q d N → Q d N} (hc : Continuous (Function.uncurry b))
    (hπ : ∀ g h : G d, b g ((π₀ d N) h) = (π₀ d N) (g*h))
    (he : ∀ g (E : Set (Q d N)), b g ⁻¹' E = pullEvent g E)
    (U V : PositiveCompacts (G d)) {f : Q d N → ℝ} (hm : Measurable f)
    {B : ℝ} (hb : ∀ q, |f q| ≤ B)
    {T : Set (Q d N)} (ht : MeasurableSet T) {K : Set (G d)} (hk : T ⊆ (π₀ d N) '' K)
    (h : ∀ g ∈ K, ∀ a ∈ U, a*g⁻¹ ∈ V) :
    (∫ q in T, f q^2 ∂μ) ≤ 2*(avg b U f ((π₀ d N) 1))^2 +
      2*volRatio U V*(∫ q, osc b V f q ∂μ) := by
  have := average_probability V
  let E := fun q => osc b V f q
  have hiE : Integrable E μ :=
    (average_energy μ (av V) hc.measurable (action_preserves μ hi hc he) hm hb).2.1
  let c := avg b U f ((π₀ d N) 1)
  have hp : ∀ q, 0 ≤ E q := fun q => integral_nonneg fun _ => sq_nonneg _
  let D := 2*volRatio U V
  have hD : 0 ≤ D := by unfold D; positivity
  have hj : Integrable (fun q => 2*c^2 + D*E q) μ :=
    (integrable_const _).add (hiE.const_mul _)
  refine le_trans (setIntegral_mono_on (square_int hm hb).integrableOn hj.integrableOn ht ?_) ?_
  · intro q hq
    obtain ⟨g,hg,rfl⟩ := hk hq
    have hh := common_average hd hc hπ U V hm hb _ (h g hg) ((π₀ d N) g)
    rw [hπ,inv_mul_cancel] at hh
    change (c - f _)^2 ≤ volRatio U V * E _ at hh
    unfold D
    linarith only [hh,sq_nonneg (2*c-f ((π₀ d N) g))]
  refine (setIntegral_le_integral hj (ae_of_all _ fun q => add_nonneg
    (by positivity) (mul_nonneg hD (hp q)))).trans_eq ?_
  rw [integral_add (integrable_const _) (hiE.const_mul _),integral_const_mul,
    integral_const,probReal_univ,one_smul,integral_const_mul]

theorem motion_energy (hd : 1 ≤ d) (μ : Measure (Quotient (cosetRel d N))) [IsProbabilityMeasure μ]
    (hi : ∀ (a : motions d) (E : Set (Quotient (cosetRel d N))),
      MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E)
    {b : G d → Q d N → Q d N} (hc : Continuous (Function.uncurry b))
    (hπ : ∀ g h : G d, b g ((π₀ d N) h) = (π₀ d N) (g*h))
    (he : ∀ g (E : Set (Q d N)), b g ⁻¹' E = pullEvent g E)
    (U V : PositiveCompacts (G d)) {f : Q d N → ℝ} (hm : Measurable f)
    {B : ℝ} (hb : ∀ q, |f q| ≤ B)
    (g : G d) (h : ∀ a ∈ U, a*g ∈ V) (hs : (U : Set (G d)) ⊆ V) :
    (∫ q, (f (b g q)-f q)^2 ∂μ) ≤ 4*volRatio U V*(∫ q, osc b V f q ∂μ) := by
  have := average_probability V
  let E := fun q => osc b V f q
  obtain ⟨mE,iE,_⟩ := average_energy μ (av V) hc.measurable (action_preserves μ hi hc he) hm hb
  have hp := action_preserves μ hi hc he g
  have hg : Integrable (fun q => E (b g q)) μ := hp.integrable_comp_of_integrable iE
  have hj : Integrable (fun q => (f (b g q)-f q)^2) μ :=
    square_int ((hm.comp hp.measurable).sub hm) (B := B+B) fun q =>
      (abs_sub _ _).trans (add_le_add (hb _) (hb _))
  have hl : Integrable (fun q => 2*volRatio U V * (E (b g q) + E q)) μ :=
    (hg.add iE).const_mul _
  refine le_trans (integral_mono hj hl ?_) ?_
  · intro q
    have h₁ := common_average hd hc hπ U V hm hb g h q
    have h₂ := common_average hd hc hπ U V hm hb 1
      (fun a ha => by rw [mul_one]; exact hs ha) (b g q)
    have h1 : b 1 (b g q) = b g q := by
      generalize b g q = z
      induction z using Quotient.inductionOn with
      | _ x => rw [hπ,one_mul]
    rw [h1] at h₂
    unfold E
    linarith only [h₁,h₂,sq_nonneg (2*avg b U f (b g q) - f q - f (b g q))]
  rw [integral_const_mul,integral_add hg iE,preserve_integral hp (f := E) mE]
  unfold E
  exact le_of_eq (by ring)

end SharpDistanceProfilesRationalPointsSpheres
