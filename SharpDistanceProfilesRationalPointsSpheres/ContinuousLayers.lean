/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.InitialIntervals

/-!
# Layer integrals for the continuous height distribution

Exchange the scaled height and level variables. The initial interval at
each level has the same power integral whether its right endpoint is
included or omitted.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


theorem layer_power {b y : ℝ} (hd : 1 ≤ d) (hb : 0 ≤ b) {f : ℝ → ℝ}
    (hl : Ioo 0 b ⊆ {s | 0 < s ∧ y < f s}) (hu : {s | 0 < s ∧ y < f s} ⊆ Ioc 0 b) :
    ((2:ℝ)*d) * (∫ s in Ioi (0:ℝ), if y < f s then s^(2*d-1) else 0) = (b^2)^d := by
  have he : (fun s => if y < f s then s^(2*d-1) else (0:ℝ)) =ᵐ[volume.restrict (Ioi 0)]
      fun s => if s < b then s^(2*d-1) else 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (Ioo_ae_eq_Ioc (a := 0) (b := b) (μ := volume))] with s hs hae
    have h : y < f s ↔ s < b := ⟨fun h => (show s ∈ Ioo 0 b from hae.mpr (hu ⟨hs,h⟩)).2,
      fun h => (hl ⟨hs,h⟩).2⟩
    simp [h]
  rw [integral_congr_ae he]
  change _ * (∫ s in Ioi (0:ℝ), (Iio b).indicator (fun s : ℝ => s^(2*d-1)) s) = _
  rw [setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hb,integral_pow,← Nat.cast_succ,Nat.succ_eq_add_one,
    Nat.sub_add_cancel (by omega : 1 ≤ 2*d),zero_pow (by omega : 2*d ≠ 0),sub_zero,
    Nat.cast_mul,Nat.cast_ofNat,pow_mul]
  have hp : 0 < d := hd
  field_simp

theorem continuous_layers {k : ℕ} {f : ℝ → ℝ} (hm : AntitoneOn f (Ioi 0))
    (hn : ∀ s : ℝ, 0 < s → 0 ≤ f s)
    (hi : IntegrableOn (fun s => s^k * f s) (Ioi 0)) :
    IntegrableOn (fun y => ∫ s in Ioi (0:ℝ), if y < f s then s^k else 0) (Ioi 0) ∧
    (∫ y in Ioi (0:ℝ), ∫ s in Ioi (0:ℝ), if y < f s then s^k else 0) =
      ∫ s in Ioi (0:ℝ), s^k * f s := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F := fun s y : ℝ => if y < f s then s^k else 0
  have hf : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) := by
    have h : AEMeasurable f μ := aemeasurable_restrict_of_antitoneOn measurableSet_Ioi hm
    change AEStronglyMeasurable ({p : ℝ × ℝ | p.2 < f p.1}.indicator (fun p => p.1^k)) _
    exact ((measurable_fst.pow_const k).aemeasurable.indicator₀
      (nullMeasurableSet_lt measurable_snd.aemeasurable h.comp_fst)).aestronglyMeasurable
  have he (s : ℝ) (hs : 0 < s) : (∫ y, F s y ∂μ) = s^k * f s := by
    change (∫ y in Ioi 0, (Iio (f s)).indicator (fun _ => s^k) y) = _
    rw [setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,setIntegral_const,
      Real.volume_real_Ioo_of_le (hn s hs),sub_zero,smul_eq_mul,mul_comm]
  have hF : Integrable (Function.uncurry F) (μ.prod μ) := by
    apply (integrable_prod_iff hf).mpr
    constructor
    · refine Eventually.of_forall fun s => ?_
      change Integrable ((Iio (f s)).indicator (fun _ => s^k)) μ
      rw [integrable_indicator_iff measurableSet_Iio,IntegrableOn,show μ = volume.restrict (Ioi 0) from rfl,
        Measure.restrict_restrict measurableSet_Iio,Iio_inter_Ioi]
      exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    · apply hi.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs' : 0 < s := hs
      rw [← he s hs']
      apply integral_congr_ae
      filter_upwards with y
      rw [Real.norm_eq_abs,abs_of_nonneg]
      · rfl
      change 0 ≤ F s y
      unfold F
      split <;> positivity
  refine ⟨hF.integral_prod_right,?_⟩
  change (∫ y, ∫ s, F s y ∂μ ∂μ) = _
  rw [← integral_integral_swap hF]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact he s hs

end SharpDistanceProfilesRationalPointsSpheres
