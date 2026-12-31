/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.PowerError
public import SharpDistanceProfilesRationalPointsSpheres.Cutoff
public import SharpDistanceProfilesRationalPointsSpheres.Truncation

/-!
# Removing the tail error from the normalized moment

The common cutoff and decay estimates control the integrated error
uniformly at the origin and at infinity.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology

theorem integrated_error (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {α p B C K : ℝ} (hα : α ∈ Ico (0:ℝ) 1) (hp : (d:ℝ) < p) (hB : 0 < B) (hK : 0 < K)
    (he : ∀ᶠ T in (atTop : Filter ℝ), ∀ t : ℝ, 1 ≤ t →
      |tail A (α*T) T t - tailSum A (α*T) T t| ≤ C / t ^ (d+1))
    (hb : ∀ᶠ T in (atTop : Filter ℝ), ∀ t : ℝ, 0 < t →
      |tail A (α*T) T t - tailSum A (α*T) T t| ≤ B / (max 1 t) ^ d)
    (hz : ∀ᶠ T in (atTop : Filter ℝ), ∀ t : ℝ, K * Real.sqrt T ≤ t →
      tail A (α*T) T t = 0 ∧ tailSum A (α*T) T t = 0) :
    Tendsto (fun T : ℝ => moment A α p T / T ^ ((p-d)/2) -
      ∑ v ∈ (finite_section (d := d) T).toFinset, height v ^ (-((d:ℝ)+p)/2) *
        radialMoment d (spectrum A v) α (inWindow A (α*T) T v) p) atTop (𝓝 0) := by
  let _ := sigma_probability d
  let F := fun T u : ℝ => Real.sqrt T ^ d * tail A (α*T) T (Real.sqrt T * u ^ p⁻¹)
  let G := fun T u : ℝ => Real.sqrt T ^ d * tailSum A (α*T) T (Real.sqrt T * u ^ p⁻¹)
  let b := (Iio (K^p)).indicator (fun u : ℝ => B / (u ^ p⁻¹)^d)
  have hp0 := lt_of_le_of_lt (Nat.cast_nonneg d) hp
  have hi : IntegrableOn b (Ioi 0) := scaled_majorant hp hK
  have hm : ∀ᶠ T in (atTop : Filter ℝ),
      AEStronglyMeasurable (F T - G T) (volume.restrict (Ioi (0:ℝ))) := by
    filter_upwards [eventually_gt_atTop 0] with T hT
    have hanti : Antitone (tail A (α*T) T) := fun s t hst =>
      measureReal_mono (fun _ h => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hst) h)
        (measure_ne_top _ _)
    have hF : Measurable (F T) := measurable_const.mul (hanti.measurable.comp
      (measurable_const.mul (measurable_id.pow_const _)))
    exact hF.aestronglyMeasurable.sub (integrated_signal hd hN ha hα hp0 hT).1.aestronglyMeasurable
  have hbound : ∀ᶠ T in (atTop : Filter ℝ),
      ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)), ‖(F T - G T) u‖ ≤ b u := by
    filter_upwards [hb,hz,eventually_gt_atTop 0] with T h h0 hT
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 := mem_Ioi.mp hu
    have hs := Real.sqrt_pos.mpr hT
    have hv := Real.rpow_pos_of_pos hu0 p⁻¹
    dsimp only [Pi.sub_apply,F,G,b]
    by_cases hx : u < K^p
    · rw [indicator_of_mem (mem_Iio.mpr hx),← mul_sub,Real.norm_eq_abs,abs_mul,
        abs_of_pos (pow_pos hs d)]
      have ht := mul_pos hs hv
      refine (mul_le_mul_of_nonneg_left ((h _ ht).trans (div_le_div_of_nonneg_left hB.le
        (pow_pos ht d) (pow_le_pow_left₀ ht.le (le_max_right _ _) _))) (pow_pos hs d).le).trans_eq ?_
      rw [mul_pow]
      field_simp
    · have hle := not_lt.mp (mt (Real.rpow_inv_lt_iff_of_pos hu0.le hK.le hp0).mp hx)
      obtain ⟨h1,h2⟩ := h0 (Real.sqrt T * u ^ p⁻¹) (by rw [mul_comm K]; exact mul_le_mul_of_nonneg_left hle hs.le)
      rw [indicator_of_notMem (show u ∉ Iio (K^p) from hx),h1,h2]
      simp
  have ht := tendsto_integral_filter_of_dominated_convergence
    (F := fun T => F T - G T) (f := fun _ => (0:ℝ)) b hm hbound hi
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => scaled_error_zero (p := p) hu he)
  rw [integral_zero] at ht
  apply ht.congr'
  filter_upwards [hm,hbound,eventually_gt_atTop 0,window_moments hd hN ha hα] with T hm' hb' hT hw
  have hg : IntegrableOn (G T) (Ioi 0) := (integrated_signal hd hN ha hα hp0 hT).1
  have hf : IntegrableOn (F T) (Ioi 0) := by
    simpa only [IntegrableOn,sub_add_cancel] using ((Integrable.mono' hi hm' hb').add hg)
  simp only [Pi.sub_apply]
  rw [integral_sub hf hg]
  unfold F G
  rw [rescaled_moment hp0 hT hw.1 (hw.2.2 p hp0),
    (integrated_signal hd hN ha hα hp0 hT).2]

end SharpDistanceProfilesRationalPointsSpheres
