/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.CountMean
public import SharpDistanceProfilesRationalPointsSpheres.TimeRatio
public import SharpDistanceProfilesRationalPointsSpheres.OrbitLower

/-!
# A positive limiting mean

The comparison at a fixed motion can lose a factor depending on the
motion. Only the upper bound used for domination has to be uniform.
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

theorem translated_positive (hd : 1 ≤ d) (hN : 1 ≤ N) (v : primitive d) (g : G d) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun T => cnt N v g T) atTop (𝓝 c) := by
  obtain ⟨c,hc⟩ := translated_limit hd hN v g
  obtain ⟨X,hX,hg⟩ := time_bound g
  obtain ⟨b,hb,he⟩ := orbit_lower hd hN v
  refine ⟨c,lt_of_lt_of_le (show 0 < b / X^d by positivity) (ge_of_tendsto hc ?_),hc⟩
  filter_upwards [(tendsto_id.atTop_div_const hX).eventually he,eventually_gt_atTop 0] with T h hT
  change b ≤ scaledCount (orbit N v) (T/X) at h
  unfold scaledCount at h
  refine le_trans (div_le_div_of_nonneg_right h (by positivity : 0 ≤ X^d)) ?_
  rw [div_pow,div_div_eq_mul_div, mul_div_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hX.ne')]
  have hi : {w ∈ orbit N v | height w ≤ T/X}.ncard ≤
      {w ∈ orbit N v | htg g w ≤ T}.ncard :=
    ncard_le_ncard (fun w hw => ⟨hw.1,(hg w).trans
      ((le_div_iff₀' hX).mp hw.2)⟩) ((translated_finite g T).subset fun _ h => h.2)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hi) (by positivity)

theorem mean_limit (hd : 1 ≤ d) (hN : 1 ≤ N) (μ : Measure (Q d N)) [IsProbabilityMeasure μ]
    (v : primitive d) : ∃ c : ℝ, 0 < c ∧
      Tendsto (fun T => mf N v μ T / T^d) atTop (𝓝 c) := by
  choose c hp hc using fun q : Q d N => translated_positive hd hN v q.out
  obtain ⟨B,hB,h⟩ := translated_bound hd N v
  let F := fun (T : ℝ) (q : Q d N) => ct N v T q / T^d
  have hm (T) : AEStronglyMeasurable (F T) μ :=
    ((count_integrable hd μ v T).div_const _).aestronglyMeasurable
  have hi : Integrable c μ := by
    refine (integrable_const B).mono' (aestronglyMeasurable_of_tendsto_ae
      (f := F) atTop hm (ae_of_all _ hc)) (ae_of_all _ fun q => ?_)
    rw [Real.norm_of_nonneg (hp q).le]
    exact le_of_tendsto (hc q) (h.mono fun _ he => he _)
  refine ⟨∫ q, c q ∂μ,?_,?_⟩
  · rw [integral_pos_iff_support_of_nonneg (fun q => (hp q).le) hi,
      show Function.support c = univ by ext; simp [Function.mem_support,(hp _).ne']]
    simp
  simp_rw [← integral_div]
  refine tendsto_integral_filter_of_dominated_convergence (F := F) (fun _ => B)
    (Eventually.of_forall hm) ?_ (integrable_const _) (ae_of_all _ hc)
  filter_upwards [h,eventually_gt_atTop 0] with T ht hT
  refine ae_of_all _ fun q => ?_
  rw [Real.norm_of_nonneg (show 0 ≤ F T q by unfold F; positivity)]
  exact ht _

end SharpDistanceProfilesRationalPointsSpheres
