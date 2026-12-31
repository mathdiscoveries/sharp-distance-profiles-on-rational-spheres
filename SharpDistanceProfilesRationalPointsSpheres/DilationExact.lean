/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.DilationMaximum
public import SharpDistanceProfilesRationalPointsSpheres.DilationPower

/-!
# Rigidity of the averaged count

Apply the maximum principle to the absolute error with a small power penalty.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology

theorem dilation_exact (hd : 1 ≤ d) {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {r : Ω → ℝ} (hm : Measurable r)
    (hr : ∀ a, 0 < r a) {b B : ℝ} (hb : 0 < b)
    (hB : ∀ᵐ a ∂ν, r a ∈ Icc b B) {m : ℝ → ℝ} (h : Measurable m)
    (he : ∀ T : ℝ, 0 < T → m T = ∫ a, m (T / r a) ∂ν)
    {c : ℝ} (hp : 0 < c) (hc : Tendsto (fun T => m T / T^d) atTop (𝓝 c))
    (hz : Tendsto m (𝓝 0) (𝓝 0))
    (hl : ∀ R, ∃ D, ∀ t ≤ R, ‖m t‖ ≤ D)
    (hu : ∃ E, MeasurableSet E ∧ 0 < ν.real E ∧ ∀ a ∈ E, r a ≤ 3/4) :
    ∀ t, 0 < t → m t = c*t^d := by
  have hw := dilation_power ν hm hr hb hB h he hp hc
  have hv : Integrable (fun a => (r a ^ d)⁻¹) ν :=
    Integrable.of_integral_ne_zero (by rw [hw]; norm_num)
  have hpow (T : ℝ) : Integrable (fun a => (T/r a)^d) ν := by
    simp_rw [div_pow,div_eq_mul_inv]
    exact hv.const_mul _
  have hpe (T : ℝ) : (∫ a, (T/r a)^d ∂ν) = T^d := by
    simp_rw [div_pow,div_eq_mul_inv,integral_const_mul,hw,mul_one]
  have hi (T : ℝ) (ht : 0 < T) : Integrable (fun a => m (T/r a)) ν := by
    obtain ⟨D,hD⟩ := hl (T/b)
    exact (integrable_const D).mono' (h.comp (measurable_const.div hm)).aestronglyMeasurable
      (hB.mono fun a ha => hD _ (div_le_div_of_nonneg_left ht.le hb ha.1))
  have H (ε : ℝ) (hε : 0 < ε) :
      ∀ t, 0 < t → |m t - c*t^d| - ε*t^d ≤ 0 := by
    refine dilation_max ν hr hu ?_ ?_ ?_ ?_ ?_
    · have h0 : Tendsto (fun t : ℝ => t^d) (𝓝 0) (𝓝 0) := by
        simpa [zero_pow (show d ≠ 0 by omega)] using
          (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).pow d
      simpa using ((hz.sub (h0.const_mul c)).abs.sub (h0.const_mul ε))
    · filter_upwards [hc.eventually (Metric.ball_mem_nhds c hε),eventually_gt_atTop 0] with t h' ht
      rw [Real.dist_eq,div_sub' (by positivity : t^d ≠ 0),mul_comm (t^d) c,abs_div,
        abs_of_pos (by positivity : 0 < t^d),div_lt_iff₀ (by positivity)] at h'
      exact sub_nonpos.mpr h'.le
    · intro R
      obtain ⟨D,hD⟩ := hl R
      refine ⟨D + c*R^d,fun t ht ht' => ?_⟩
      refine (sub_le_self _ (by positivity)).trans ((abs_sub _ _).trans
        (add_le_add (hD t ht') ?_))
      rw [abs_of_pos (by positivity : 0 < c*t^d)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le ht' _) hp.le
    · exact fun t ht => ((hi t ht).sub ((hpow t).const_mul c)).abs.sub ((hpow t).const_mul ε)
    intro t ht
    have hi' : Integrable (fun a => |m (t/r a) - c*(t/r a)^d|) ν :=
      ((hi t ht).sub ((hpow t).const_mul c)).abs
    rw [integral_sub hi' ((hpow t).const_mul ε),
      integral_const_mul,hpe]
    refine sub_le_sub ?_ le_rfl
    have H := abs_integral_le_integral_abs (μ := ν) (f := fun a => m (t/r a) - c*(t/r a)^d)
    rw [integral_sub (hi t ht) ((hpow t).const_mul c),integral_const_mul,hpe,← he t ht] at H
    exact H
  intro t ht
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  by_contra hne
  have hs := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
  have h' := H (|m t - c*t^d| / t^d / 2) (by positivity) t ht
  field_simp at h'
  linarith

end SharpDistanceProfilesRationalPointsSpheres
