/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.TranslatedProduct

/-!
# Normalized counts over the whole space of frames

The cap probability is at most one for every translate. This gives one
bound valid on the entire quotient at all sufficiently large heights.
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

theorem translated_limit (hd : 1 ≤ d) (hN : 1 ≤ N) (v : primitive d) (g : G d) :
    ∃ c : ℝ, Tendsto (fun T => cnt N v g T) atTop (𝓝 c) := by
  obtain ⟨μ,hμ,hi⟩ := invariant_probability d N hd hN
  obtain ⟨c,hc⟩ := translated_product g hd μ hi v
  obtain ⟨b,hb,hb'⟩ := scaled_area hd v
  refine ⟨c/b,(hc.div hb' hb.ne').congr' ?_⟩
  filter_upwards [hb'.eventually (lt_mem_nhds hb)] with T hT
  exact mul_div_cancel_right₀ _ (ne_of_gt hT)

theorem translated_bound (hd : 1 ≤ d) (N : ℕ) (v : primitive d) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ T in (atTop : Filter ℝ), ∀ g : G d, cnt N v g T ≤ B := by
  obtain ⟨b,hb,hb'⟩ := scaled_area hd v
  let := sigma_probability d
  refine ⟨1/(b/2),by positivity,?_⟩
  filter_upwards [hb'.eventually (lt_mem_nhds (half_lt_self hb)),eventually_gt_atTop (0:ℝ)]
    with T ht hT g
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (le_of_lt ht) (by positivity)) ?_
  rw [← translated_cap_count g N v hT le_rfl]
  exact measureReal_le_one

end SharpDistanceProfilesRationalPointsSpheres
