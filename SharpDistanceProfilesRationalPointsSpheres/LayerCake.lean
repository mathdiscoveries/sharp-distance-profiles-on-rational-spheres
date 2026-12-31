/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.TailTransfer
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Integrating strict tails

The layer-cake formula puts expectations on different probability spaces on
the same half-line. The power substitution is made in the level sets.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology
variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem integrable_of_strict_tails {g : X → ℝ} {bound : ℝ → ℝ}
    (hm : Measurable g) (hn : 0 ≤ᵐ[μ] g) (hi : IntegrableOn bound (Ioi 0))
    (hb : ∀ t : ℝ, 0 < t → μ.real {x | t < g x} ≤ bound t) : Integrable g μ := by
  refine ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩
  rw [lintegral_eq_lintegral_meas_lt μ hn hm.aemeasurable]
  apply lt_of_le_of_lt _ (Integrable.lintegral_lt_top hi)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    ENNReal.ofReal_le_ofReal (hb t ht)

theorem integral_of_strict_tails {g : X → ℝ} {F : ℝ → Z → ℝ} {bound : ℝ → ℝ}
    (hm : Measurable g) (hn : 0 ≤ᵐ[μ] g) (hi : IntegrableOn bound (Ioi 0))
    (hF : ∀ᶠ T in (atTop : Filter ℝ), Integrable (F T) ν ∧ 0 ≤ᵐ[ν] F T ∧
      ∀ t : ℝ, 0 < t → ν.real {x | t < F T x} ≤ bound t)
    (hl : ∀ t : ℝ, 0 < t → Tendsto (fun T => ν.real {x | t < F T x}) atTop
      (𝓝 (μ.real {x | t < g x}))) :
    Integrable g μ ∧ Tendsto (fun T => ∫ x, F T x ∂ν) atTop (𝓝 (∫ x, g x ∂μ)) := by
  have hg := integrable_of_strict_tails hm hn hi fun t ht =>
    le_of_tendsto (hl t ht) (hF.mono fun _ h => h.2.2 t ht)
  refine ⟨hg,?_⟩
  rw [hg.integral_eq_integral_meas_lt hn]
  refine Tendsto.congr' (f₁ := fun T => ∫ t in Ioi 0, ν.real {x | t < F T x})
    (hF.mono fun T h => (h.1.integral_eq_integral_meas_lt h.2.1).symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun T t => ν.real {x | t < F T x}) (f := fun t => μ.real {x | t < g x})
    bound ?_ ?_ hi ?_
  · refine Eventually.of_forall fun T => Measurable.aestronglyMeasurable ?_
    exact Antitone.measurable (fun _ _ hst =>
      measureReal_mono (fun _ h => lt_of_le_of_lt hst h) (measure_ne_top _ _))
  · filter_upwards [hF] with T h
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact h.2.2 t ht
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hl t ht

theorem power_tail_integrable {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) d) (B : ℝ) :
    IntegrableOn (fun t : ℝ => B / (max 1 (t ^ p⁻¹))^d) (Ioi 0) := by
  have h0 := hp.1
  have he : -(p⁻¹ * d) < (-1:ℝ) := by
    rw [neg_lt_neg_iff,inv_mul_eq_div,lt_div_iff₀ h0,one_mul]
    exact hp.2
  have h1 : IntegrableOn (fun t : ℝ => B / (max 1 (t ^ p⁻¹))^d) (Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt he zero_lt_one).const_mul B).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := le_of_lt ht
    have ht0 := zero_le_one.trans ht1
    rw [max_eq_right (Real.one_le_rpow ht1 (inv_nonneg.mpr h0.le)),Real.rpow_neg ht0,
      Real.rpow_mul_natCast ht0,div_eq_mul_inv]
  have h2 : IntegrableOn (fun t : ℝ => B / (max 1 (t ^ p⁻¹))^d) (Icc 0 1) := by
    apply ContinuousOn.integrableOn_Icc
    apply Continuous.continuousOn
    exact continuous_const.div (continuous_const.max (continuous_id.rpow_const
      (fun _ => Or.inr (inv_nonneg.mpr h0.le)) ) |>.pow _) (fun _ => by
        exact pow_ne_zero _ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne')
  exact (h2.union h1).mono_set fun t ht => (le_or_gt t 1).imp (fun h => ⟨le_of_lt ht,h⟩) id

omit [IsFiniteMeasure μ] in
theorem strict_power_tail {Y : X → ℝ≥0∞} (hf : ∀ᵐ x ∂μ, Y x < ∞)
    {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    μ.real {x | t < (Y x).toReal ^ p} = μ.real {x | ENNReal.ofReal (t ^ p⁻¹) < Y x} := by
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hf] with x hx
  simp only [← Real.rpow_inv_lt_iff_of_pos ht.le ENNReal.toReal_nonneg hp,
    ← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hx.ne,
    ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _)]

end SharpDistanceProfilesRationalPointsSpheres
