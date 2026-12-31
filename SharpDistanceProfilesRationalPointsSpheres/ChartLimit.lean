/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Regroup
public import SharpDistanceProfilesRationalPointsSpheres.AxisAverage
public import SharpDistanceProfilesRationalPointsSpheres.Distribution
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Determining the total count from the Gaussian series

The packing bound on the sphere dominates the chart sum uniformly.
A limit of the normalized primitive count is therefore determined by
the volume of the four-ball and the reciprocal square norm series.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology
local notation "GZ" => GaussianInt

local notation "NZ" => {a : GZ // a ≠ 0}

theorem chart_formula (X : ℝ) :
    (∑' v : primitive 2, if (chartScale v : ℝ) * height v ≤ X then (1:ℝ) else 0) =
    (scaledCount (d := 2) univ X + scaledCount (d := 2) univ (X/2) / 2) * X^2 / 3 := by
  have he (T : ℝ) : (∑' v : primitive 2, if height v ≤ T then (1:ℝ) else 0) =
      scaledCount (d := 2) univ T * T^2 := by
    rw [← lattice_indicator height T,scaledCount]
    by_cases ht : T = 0
    · rw [ht,show {i : primitive 2 | height i ≤ 0} = ∅ from
        eq_empty_of_forall_notMem fun i hi => (ht_pos i).not_ge hi]
      simp
    simp [div_mul_cancel₀ _ (pow_ne_zero 2 ht),Set.ncard]
  have h := axis_average X
  rw [he,he] at h
  linear_combination h/3

theorem chart_asymptotic {c Z : ℝ} (hc : Tendsto (scaledCount (d := 2) univ) atTop (𝓝 c))
    (hz : HasSum (fun a : NZ => ((a.val.norm : ℝ)^2)⁻¹) Z) :
    c * Z = Real.pi^2 := by
  let S := scaledCount (d := 2) univ
  let F (T : ℝ) (a : NZ) := (S (T / a.val.norm) + S (T / a.val.norm / 2) / 2) / 3 *
    ((a.val.norm : ℝ)^2)⁻¹
  have pos (a : NZ) : 0 < (a.val.norm : ℝ) := Int.cast_pos.mpr (GaussianInt.norm_pos.mpr a.property)
  have hb (t : ℝ) (ht : 0 < t) : S t ∈ Icc 0 125 := by
    refine ⟨by unfold S scaledCount; positivity,(div_le_iff₀ (by positivity : 0 < t^2)).mpr ?_⟩
    convert height_count {v ∈ (univ : Set (primitive 2)) | height v ≤ t} ht.le
      (fun v hv => hv.2) using 1
    norm_num
  have hl (a : NZ) : Tendsto (fun T => F T a) atTop (𝓝 (c/2 * ((a.val.norm : ℝ)^2)⁻¹)) := by
    have h := tendsto_id.atTop_div_const (pos a)
    have h' := h.atTop_div_const (by norm_num : (0:ℝ) < 2)
    rw [show c/2 = (c + c/2)/3 by ring]
    exact (((hc.comp h).add ((hc.comp h').div_const 2)).div_const 3).mul_const _
  have hd : ∀ᶠ T in atTop, ∀ a : NZ, ‖F T a‖ ≤ 125 * ((a.val.norm : ℝ)^2)⁻¹ := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT a
    have ht := div_pos hT (pos a)
    obtain ⟨h₁,h₂⟩ := hb _ ht
    obtain ⟨h₃,h₄⟩ := hb _ (half_pos ht)
    rw [Real.norm_of_nonneg (by unfold F; positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have H := tendsto_tsum_of_dominated_convergence (f := F)
    (hz.summable.mul_left 125) hl hd
  rw [tsum_mul_left,hz.tsum_eq] at H
  have eq : c/2 * Z = Real.pi^2/2 := by
    refine tendsto_nhds_unique H (chart_count_limit.congr' ?_)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    rw [← tsum_div_const]
    refine tsum_congr fun a => ?_
    rw [chart_formula]
    unfold F S
    have ha := pos a
    field_simp
  linarith

end SharpDistanceProfilesRationalPointsSpheres
