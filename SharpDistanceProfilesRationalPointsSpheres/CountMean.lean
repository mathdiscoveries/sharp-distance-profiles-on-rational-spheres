/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.TranslatedBorel

/-!
# Bounds for the mean on the quotient

The large-cutoff bound from cap packing also supplies a constant
majorant on any bounded interval of cutoffs, including at zero.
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

theorem count_bounded (hd : 1 ≤ d) (N : ℕ) (v : primitive d) (T : ℝ) :
    ∃ B : ℝ, ∀ Y ≤ T, ∀ q : Q d N, ‖ct N v Y q‖ ≤ B := by
  obtain ⟨B,_,hB⟩ := translated_bound hd N v
  obtain ⟨X,hX,hT,hp⟩ := (hB.and ((eventually_ge_atTop T).and (eventually_gt_atTop 0))).exists
  refine ⟨B*X^d,fun Y hY q => ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  refine le_trans ?_ ((div_le_iff₀ (by positivity)).mp (hX q.out))
  apply Nat.cast_le.mpr
  exact ncard_le_ncard (fun _ h => ⟨h.1,h.2.trans (hY.trans hT)⟩)
    ((translated_finite q.out X).subset fun _ h => h.2)

theorem count_borel (N : ℕ) (v : primitive d) :
    Measurable (fun p : ℝ × Q d N => ct N v p.1 p.2) :=
  (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (translated_count_measurable N v)

theorem count_integrable (hd : 1 ≤ d) (μ : Measure (Q d N)) [IsProbabilityMeasure μ]
    (v : primitive d) (T : ℝ) : Integrable (fun q => ct N v T q) μ := by
  obtain ⟨B,hB⟩ := count_bounded hd N v T
  exact (integrable_const B).mono'
    ((count_borel N v).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ (hB T le_rfl))

theorem count_vanish (hd : 1 ≤ d) (μ : Measure (Q d N)) [IsProbabilityMeasure μ]
    (v : primitive d) : Tendsto (fun T => mf N v μ T) (𝓝 0) (𝓝 0) := by
  obtain ⟨B,hB⟩ := count_bounded hd N v 1
  conv_rhs => rw [show (0:ℝ) = ∫ _ : Q d N, (0:ℝ) ∂μ by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    (Eventually.of_forall fun T => (count_integrable hd μ v T).aestronglyMeasurable)
    ((ge_mem_nhds one_pos).mono fun T h => ae_of_all _ (hB T h))
    (integrable_const _) (ae_of_all _ fun q => ?_)
  have hf := translated_finite q.out 1
  have he : ∀ᶠ T in 𝓝 (0:ℝ), ∀ w ∈ {w : primitive d | htg q.out w ≤ 1}, T < htg q.out w :=
    hf.eventually_all.mpr fun w _ => gt_mem_nhds (ray_future q.out w).1
  apply tendsto_const_nhds.congr'
  filter_upwards [he,ge_mem_nhds one_pos] with T ht ht'
  have h : {w ∈ orbit N v | htg q.out w ≤ T} = ∅ :=
    eq_empty_of_forall_notMem fun w hw => (ht w (hw.2.trans ht')).not_ge hw.2
  simp [h]

end SharpDistanceProfilesRationalPointsSpheres
