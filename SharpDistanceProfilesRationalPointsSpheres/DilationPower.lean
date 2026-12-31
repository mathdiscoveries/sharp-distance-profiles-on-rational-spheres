/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.CountMean

/-!
# The power preserved by a random dilation

Pass the harmonic mean equation to the limit at infinity.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology

theorem dilation_power {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {r : Ω → ℝ} (hm : Measurable r)
    (hr : ∀ a, 0 < r a) {b B : ℝ} (hb : 0 < b)
    (hB : ∀ᵐ a ∂ν, r a ∈ Icc b B) {m : ℝ → ℝ} (h : Measurable m)
    (he : ∀ T : ℝ, 0 < T → m T = ∫ a, m (T / r a) ∂ν)
    {c : ℝ} (hp : 0 < c) (hc : Tendsto (fun T => m T / T^d) atTop (𝓝 c)) :
    (∫ a, (r a ^ d)⁻¹ ∂ν) = 1 := by
  let F := fun T a => m (T/r a) / T^d
  have he' (T : ℝ) (a : Ω) : F T a = m (T/r a) / (T/r a)^d * (r a ^ d)⁻¹ := by
    unfold F
    rw [div_pow,div_div_eq_mul_div,mul_div_right_comm, mul_inv_cancel_right₀ (pow_ne_zero _ (hr a).ne')]
  have hB' : 0 < B := by obtain ⟨a,ha⟩ := hB.exists; exact (hr a).trans_le ha.2
  have ht : Tendsto (fun T => ∫ a, F T a ∂ν) atTop (𝓝 c) := by
    apply hc.congr'
    filter_upwards [eventually_gt_atTop 0] with T hT
    simp only [F,integral_div,← he T hT]
  have ht' : Tendsto (fun T => ∫ a, F T a ∂ν) atTop
      (𝓝 (∫ a, c * (r a ^ d)⁻¹ ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (c+1)/b^d)
      (Eventually.of_forall fun T => ((h.comp (measurable_const.div hm)).div_const _).aestronglyMeasurable)
      ?_ (integrable_const _) (ae_of_all _ fun a => ?_)
    · have he'' := hc.norm.eventually (gt_mem_nhds (show ‖c‖ < c+1 by
        rw [Real.norm_of_nonneg hp.le]; exact lt_add_one _))
      obtain ⟨X,hX⟩ := eventually_atTop.1 he''
      filter_upwards [(tendsto_id.atTop_div_const hB').eventually (eventually_ge_atTop X),
        eventually_gt_atTop 0] with T hT hT'
      filter_upwards [hB] with a ha
      rw [he',norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (hr _).le _)),
        ← div_eq_mul_inv]
      exact div_le_div₀ (by positivity) (le_of_lt (hX _ (le_trans hT
        (div_le_div_of_nonneg_left hT'.le (hr a) ha.2))))
        (by positivity) (pow_le_pow_left₀ hb.le ha.1 _)
    simp_rw [he']
    exact (hc.comp (tendsto_id.atTop_div_const (hr a))).mul_const _
  rw [integral_const_mul] at ht'
  exact mul_left_cancel₀ hp.ne' ((tendsto_nhds_unique ht' ht).trans (mul_one c).symm)

end SharpDistanceProfilesRationalPointsSpheres
