/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.CountEndDecay
public import SharpDistanceProfilesRationalPointsSpheres.InvariantProbability

/-! A Cauchy criterion for the primitive at the identity coset. -/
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

theorem centered_primitive (hd : 1 ≤ d) (hN : 1 ≤ N) (v : primitive d) :
    ∃ c r : ℝ, Tendsto (fun T =>
      (∫ t in (0:ℝ)..T, scaledCount (orbit N v) (Real.exp t)) - c*T) atTop (𝓝 r) := by
  obtain ⟨μ,hμ,hi⟩ := invariant_probability d N hd hN
  obtain ⟨b,hc,hπ,he⟩ := quotient_action d N
  obtain ⟨U,V,C,hU,hV,h⟩ := centered_energy hd hN μ hi hc hπ he
  obtain ⟨c,_,hm⟩ := exact_count_mean hd hN μ hi v
  obtain ⟨hz,hb⟩ := count_log hd N v
  let x : Q d N := (π₀ d N) 1
  have ex (t : ℝ) : scaledCount (orbit N v) (Real.exp t) = Z N v t x := by
    have e := translated_congr (show (π₀ d N) x.out = (π₀ d N) 1 from Quotient.out_eq x)
      v (Real.exp t)
    have h1 (w : primitive d) : htg (1 : G d) w = height w := by
      change ((1 : Mat d) *ᵥ (fun i => (w.val i : ℝ))) (last d) = height w
      rw [Matrix.one_mulVec]; rfl
    simp_rw [h1] at e
    exact congrArg (fun n : ℕ => (n : ℝ) / Real.exp t ^ d) e.symm
  have e (T S : ℝ) : (∫ q, (W N v T S) q ∂μ) = c*(S-T) := by
    have hmc (t : ℝ) : (∫ q, Z N v t q ∂μ) = c := by
      rw [integral_div,hm _ (Real.exp_pos _),mul_div_cancel_right₀ _ (pow_ne_zero d (Real.exp_pos t).ne')]
    rw [log_mean hz hb]
    simp_rw [hmc,intervalIntegral.integral_const,smul_eq_mul,mul_comm]
  have hU' := (count_end_decay hd hN μ hi hc hπ v U hU).1 x
  have hV' := (count_end_decay hd hN μ hi hc hπ v V hV).2
  have H := ((hU'.pow 2).const_mul 24).add (hV'.const_mul C)
  rw [show 24*(0:ℝ)^2 + C*0 = 0 by ring] at H
  refine ⟨c,?_⟩
  rw [← cauchy_map_iff_exists_tendsto,IsUniformAddGroup.cauchy_map_iff_tendsto]
  refine ⟨inferInstance,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [H.eventually (gt_mem_nhds (show 0 < ε^2 by positivity))] with p hp
  obtain ⟨hm',B,hB⟩ := log_bounded hz hb p.1 p.2
  have hs := lt_of_le_of_lt (h _ hm' B hB) hp
  rw [e] at hs
  have hi' := log_interval hz hb x
  have ha := intervalIntegral.integral_add_adjacent_intervals (hi' 0 p.1) (hi' p.1 p.2)
  simp_rw [ex,Real.dist_eq,sub_zero]
  rw [abs_lt]
  change (c * (p.2-p.1) - (W N v (p.1) (p.2)) x)^2 < ε^2 at hs
  constructor <;> nlinarith

end SharpDistanceProfilesRationalPointsSpheres
