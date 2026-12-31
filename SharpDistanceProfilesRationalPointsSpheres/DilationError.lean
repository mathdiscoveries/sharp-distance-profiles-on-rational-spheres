/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Dilation

/-!
# Difference of the true tails at corresponding levels

The expansion errors decay one power faster than the tails.
Dilation removes the entire profile contribution at large levels.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


theorem four_atTop : Tendsto (fun T : ℝ => 4*T) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b/4)] with T hT
  linarith

theorem dilation_error (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {α : ℝ} (hα : α ∈ Ico (0:ℝ) 1)
    (he : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in (atTop : Filter ℝ),
      ∀ L ∈ Icc 0 (α*T), ∀ t : ℝ, 1 ≤ t →
        |tail A L T t - tailSum A L T t| ≤ C / t ^ (d+1)) :
    ∃ B : ℝ, ∀ᶠ T in (atTop : Filter ℝ), ∀ t : ℝ,
      |tail A (α*T) T t - 2^d * tail A (α*(4*T)) (4*T) (2*t)| ≤
        B / (max 1 t)^(d+1) := by
  obtain ⟨C,hC,h⟩ := he
  obtain ⟨M,hM,hm⟩ := profile_dilation hd hN ha hα
  have hM' := zero_lt_one.trans_le hM
  refine ⟨(1+2^d) * max C (M^(d+1)),?_⟩
  filter_upwards [h,four_atTop.eventually h,eventually_gt_atTop 0] with T h₁ h₂ hT
  intro t
  by_cases ht : M ≤ t
  · have ht' := hM.trans ht
    have ht0 := zero_lt_one.trans_le ht'
    have hx := h₁ _ ⟨mul_nonneg hα.1 hT.le,le_rfl⟩ t ht'
    have hy := h₂ _ ⟨mul_nonneg hα.1 (by positivity),le_rfl⟩ (2*t) (by linarith)
    have hz := hy.trans (div_le_div_of_nonneg_left hC.le (by positivity)
      (pow_le_pow_left₀ ht0.le (show t ≤ 2*t by linarith) (d+1)))
    rw [max_eq_right ht']
    rw [hm T hT t ht] at hx
    refine le_trans (b := (1+2^d) * C / t^(d+1)) ?_
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
        (by positivity))
    have hw := mul_le_mul_of_nonneg_left hz (show 0 ≤ (2:ℝ)^d by positivity)
    rw [← abs_of_nonneg (show 0 ≤ (2:ℝ)^d by positivity),← abs_mul,abs_of_pos (show 0 < (2:ℝ)^d by positivity)] at hw
    rw [mul_div_assoc]
    rw [abs_le] at hx hw ⊢
    constructor <;> linarith
  let _ := sigma_probability d
  have h1 (X u : ℝ) : |tail A (α*X) X u| ≤ 1 :=
    (abs_of_nonneg (show 0 ≤ tail A (α*X) X u from measureReal_nonneg)).le.trans
      measureReal_le_one
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (show 0 ≤ (2:ℝ)^d by positivity)]
  refine (add_le_add (h1 _ _) (mul_le_mul_of_nonneg_left (h1 _ _) (by positivity))).trans ?_
  rw [mul_one,le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity)
    (max_le hM (le_of_not_ge ht)) _).trans (le_max_right _ _)) (by positivity)

end SharpDistanceProfilesRationalPointsSpheres
