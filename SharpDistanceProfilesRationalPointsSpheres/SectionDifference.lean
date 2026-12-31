/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.LogSection

/-!
# Domination for the recovery of ordinary counts

Two logarithmic sections with large cutoffs have a difference controlled
by the logarithm of their ratio. For a smaller lower cutoff, the cost
of moving it to a fixed large height is bounded by one finite sum.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology

theorem section_difference (hd : 1 ≤ d) {i : Set (primitive d)} {c b : ℝ}
    (h : Tendsto (fun T => logSection i T - d*c*Real.log T) atTop (𝓝 b)) :
    ∃ B : ℝ, ∀ᶠ T in (atTop : Filter ℝ), ∀ u ∈ Ioc (0:ℝ) 1,
      ‖logSection i T - logSection i (T * u ^ (d:ℝ)⁻¹)‖ ≤ B + |c| * |Real.log u| := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨X,hX⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp h 1 zero_lt_one).and
    (eventually_gt_atTop (0:ℝ)))
  have hx := (hX X le_rfl).2
  refine ⟨2 + |logSection i X|,?_⟩
  filter_upwards [eventually_ge_atTop X] with T hT
  have ht := hx.trans_le hT
  intro u hu
  let Y := T * u ^ (d:ℝ)⁻¹
  have hu' := hu.1
  have hy : 0 < Y := by unfold Y; positivity
  have hyt : Y ≤ T := mul_le_of_le_one_right ht.le
    (Real.rpow_le_one hu.1.le hu.2 (by positivity))
  let Z := max X Y
  have hz : Z ≤ T := max_le hT hyt
  have hz' : Y ≤ Z := le_max_right _ _
  have hz0 := hy.trans_le hz'
  have h₁ := (hX T hT).1
  have h₂ := (hX Z (le_max_left _ _)).1
  rw [Real.dist_eq,abs_lt] at h₁ h₂
  have hdiff : logSection i Z - logSection i Y ≤ |logSection i X| := by
    rcases le_total X Y with hxy|hxy
    · simp [Z,max_eq_right hxy]
    have h0 := logSection_mono i hy.le
    rw [logSection_small i zero_lt_one] at h0
    rw [show Z = X by exact max_eq_left hxy]
    exact (sub_le_self _ h0).trans (le_abs_self _)
  have hlog : (d:ℝ)*(Real.log T - Real.log Z) ≤ |Real.log u| := calc
    _ ≤ d*(Real.log T - Real.log Y) := mul_le_mul_of_nonneg_left
      (sub_le_sub_left (Real.log_le_log hy hz') _) hp.le
    _ = -Real.log u := by
      unfold Y
      rw [Real.log_mul ht.ne' (by positivity),Real.log_rpow hu.1]
      field_simp
      ring
    _ ≤ _ := neg_le_abs _
  have hbound : d*c*(Real.log T - Real.log Z) ≤ |c| * |Real.log u| := by
    rw [mul_comm (d:ℝ),mul_assoc]
    exact mul_le_mul (le_abs_self _) hlog
      (mul_nonneg hp.le (sub_nonneg.mpr (Real.log_le_log hz0 hz))) (abs_nonneg _)
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (logSection_mono i hyt))]
  change logSection i T - logSection i Y ≤ _
  linarith

end SharpDistanceProfilesRationalPointsSpheres
