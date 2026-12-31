/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.GaussianSeries

/-!
# Removing a small convolution from a bounded count

If the main weight exceeds the mass of the other dilations, convergence
of the weighted sum determines convergence of the count. We control
the other dilations using dominated convergence above the limsup.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology
local notation "GZ" => GaussianInt


theorem remove_dilations {ι : Type} {w b : ι → ℝ} {a W C : ℝ}
    (hw : HasSum w W) (hp : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 < b i)
    (h : W < a) {f : ℝ → ℝ} (hf : ∀ T, 0 < T → |f T| ≤ C)
    (he : Tendsto (fun T => a * f T + ∑' i, w i * f (T / b i)) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  have hw' : 0 ≤ W := hw.nonneg hp
  have ha := hw'.trans_lt h
  let L := limsup (fun T => |f T|) atTop
  have H : (atTop : Filter ℝ).IsBoundedUnder (· ≤ ·) (fun T => |f T|) :=
    ⟨C, (eventually_gt_atTop 0).mono hf⟩
  suffices L ≤ 0 by
    rw [Metric.tendsto_nhds]
    intro ε hε
    simpa only [Real.dist_eq,sub_zero] using eventually_lt_of_limsup_lt (this.trans_lt hε) H
  by_contra! hL
  have hh : W * L < a * L := mul_lt_mul_of_pos_right h hL
  obtain ⟨R,hR,hR'⟩ := ((show ∀ᶠ x in 𝓝[>] L, L < x from self_mem_nhdsWithin).and
    (((continuous_const.mul continuous_id : Continuous (fun x : ℝ => W*x)).continuousWithinAt
      (s := Ioi L) (x := L)).eventually (gt_mem_nhds hh))).exists
  have hr : 0 < R := hL.trans hR
  let F (T : ℝ) (i : ι) := w i * max R |f (T / b i)|
  have hbnd : ∀ᶠ T in atTop, ∀ i, ‖F T i‖ ≤ w i * max R C := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht i
    have hi := hp i
    rw [Real.norm_of_nonneg (by unfold F; positivity)]
    exact mul_le_mul_of_nonneg_left (max_le_max_left _ (hf _ (div_pos ht (hb i)))) hi
  have hl (i : ι) : Tendsto (fun T => F T i) atTop (𝓝 (w i * R)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_id.atTop_div_const (hb i)).eventually
      (eventually_lt_of_limsup_lt hR H)] with T hT
    exact congrArg (w i * ·) (max_eq_left (le_of_lt hT)).symm
  have hm := tendsto_tsum_of_dominated_convergence (f := F)
    (hw.summable.mul_right (max R C)) hl hbnd
  rw [tsum_mul_right,hw.tsum_eq] at hm
  have hh' := he.abs.add hm
  rw [abs_zero,zero_add] at hh'
  obtain ⟨u,hu,hu'⟩ := exists_between hR'
  have hu'' : ∀ᶠ T in atTop, a * |f T| < u := by
    filter_upwards [hh'.eventually (gt_mem_nhds hu),hbnd] with T hT hB
    have hs := Summable.of_norm_bounded (hw.summable.mul_right (max R C)) hB
    have ht (i : ι) : ‖w i * f (T / b i)‖ ≤ F T i := by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp i)]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hp i)
    apply lt_of_le_of_lt _ hT
    rw [show a * |f T| = |a * f T| by rw [abs_mul,abs_of_pos ha]]
    apply le_trans (abs_sub (a*f T + ∑' i, w i * f (T / b i)) (∑' i, w i * f (T / b i)) |>.trans'
      (le_of_eq (by rw [add_sub_cancel_right])))
    have hg := (Summable.of_norm_bounded hs ht).norm
    have hv := (norm_tsum_le_tsum_norm hg).trans (hg.tsum_le_tsum ht hs)
    rw [Real.norm_eq_abs] at hv
    exact add_le_add le_rfl hv
  have H' : (atTop : Filter ℝ).IsCoboundedUnder (· ≤ ·) (fun T => |f T|) :=
    isCoboundedUnder_le_of_le atTop (fun T => abs_nonneg (f T))
  obtain ⟨T,hT,hT'⟩ := ((frequently_lt_of_lt_limsup
    H' ((div_lt_iff₀' ha).mpr hu')).and_eventually hu'').exists
  exact (lt_asymm hT' ((div_lt_iff₀' ha).mp hT))

end SharpDistanceProfilesRationalPointsSpheres
