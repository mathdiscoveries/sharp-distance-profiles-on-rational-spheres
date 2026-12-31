/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.CenteredEnergy
public import SharpDistanceProfilesRationalPointsSpheres.ExactCountMean
public import SharpDistanceProfilesRationalPointsSpheres.LogInterval

/-! Counts in logarithmic coordinates are locally bounded, uniformly in the translate. -/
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
local notation "ends" => (Filter.prod (atTop : Filter ℝ) (atTop : Filter ℝ))

local notation "Z" N:max v:max t:max q:max => (ct N v (Real.exp t) q / (Real.exp t)^d)
local notation "W" N:max v:max T:max S:max => (fun q : Q d N => ∫ t in T..S, Z N v t q)

theorem count_log (hd : 1 ≤ d) (N : ℕ) (v : primitive d) :
    Measurable (Function.uncurry (fun t q => Z N v t q)) ∧
    ∀ l u : ℝ, ∃ B : ℝ, ∀ t ∈ Icc l u, ∀ q, ‖Z N v t q‖ ≤ B := by
  constructor
  · exact ((count_borel N v).comp (measurable_fst.exp.prodMk measurable_snd)).div
      (measurable_fst.exp.pow_const _)
  intro l u
  obtain ⟨B,hB⟩ := count_bounded hd N v (Real.exp u)
  refine ⟨B / Real.exp l ^ d,fun t ht q => ?_⟩
  rw [norm_div,Real.norm_of_nonneg (by positivity : 0 ≤ Real.exp t ^ d)]
  exact div_le_div₀ ((norm_nonneg _).trans (hB _ (Real.exp_le_exp.mpr ht.2) q))
    (hB _ (Real.exp_le_exp.mpr ht.2) q) (by positivity)
    (pow_le_pow_left₀ (by positivity) (Real.exp_le_exp.mpr ht.1) _)

theorem count_mean_value (hd : 1 ≤ d) (v : primitive d)
    {b : G d → Q d N → Q d N}
    (hπ : ∀ g h : G d, b g ((π₀ d N) h) = (π₀ d N) (g*h))
    (V : PositiveCompacts (G d)) (hV : ((∀ k : G d, (∀ z, (k.val *ᵥ z) (last d) = z (last d)) →
    MeasurePreserving (fun a => a*k) (av V) (av V)) ∧
    (∃ b B : ℝ, 0 < b ∧ ∀ᵐ a ∂(av V), rad a ∈ Icc b B)))
    (t : ℝ) (q : Q d N) :
    (∫ a, Z N v t (b a q) ∂(av V)) =
      ∫ a, (rad a ^ d)⁻¹ * Z N v (t - Real.log (rad a)) q ∂(av V) := by
  have := average_probability V
  obtain ⟨hk,l,u,hl,hu⟩ := hV
  rw [integral_div]
  have h : (∫ a, ct N v (Real.exp t) (b a q) ∂(av V)) =
      ∫ a, num N v q.out (Real.exp t / rad a) ∂(av V) := by
    refine Eq.trans ?_ (averaged_count (av V) hk hl (hu.mono fun _ h => h.1) hd N v
      q.out (Real.exp_pos t))
    apply integral_congr_ae
    refine ae_of_all _ fun a => congrArg (Nat.cast : ℕ → ℝ) (translated_congr ?_ v _)
    rw [Quotient.out_eq,← hπ,Quotient.out_eq]
  rw [h,← integral_div]
  apply integral_congr_ae
  refine ae_of_all _ fun a => ?_
  dsimp only
  rw [Real.exp_sub,Real.exp_log (radial_pos a),div_pow,div_div_eq_mul_div,
    ← mul_div_assoc,mul_left_comm,inv_mul_cancel₀ (pow_ne_zero _ (radial_pos a).ne'),mul_one]

end SharpDistanceProfilesRationalPointsSpheres
