/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.TailBounds
public import SharpDistanceProfilesRationalPointsSpheres.Descent

/-!
# Consequences of the two tail estimates

Transfer the bound for the finite profile sum through a uniform error
estimate and then through pointwise convergence. This step uses no
assumption about invariance of the limiting probability.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical Topology
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


theorem tail_decay (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    (hf : (range (orbit (d := d) N)).Finite) {α : ℝ} (hα : α ∈ Ico (0:ℝ) 1)
    (herr : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in (atTop : Filter ℝ), ∀ t : ℝ, 1 ≤ t →
      |tail A (α*T) T t - tailSum A (α*T) T t| ≤ C / t^(d+1)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ T in (atTop : Filter ℝ), ∀ t : ℝ, 0 ≤ t →
      tail A (α*T) T t ≤ B / (max 1 t)^d := by
  obtain ⟨C,hC,he⟩ := herr
  obtain ⟨D,hD,hu⟩ := tail_sum_bound hd hN ha hf hα
  refine ⟨1 + (C+D),by linarith,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with T hT ht
  intro t ht0
  rcases le_total t 1 with h|h
  · have := sigma_probability d
    rw [max_eq_left h,one_pow,div_one]
    exact le_trans (measureReal_le_one) (by linarith)
  rw [max_eq_right h]
  have hd' := hu T ht (α*T) ⟨mul_nonneg hα.1 ht.le,le_rfl⟩ t ht0
  rw [max_eq_right h] at hd'
  have ht1 := zero_lt_one.trans_le h
  have hcd : C / t^(d+1) ≤ C / t^d :=
    div_le_div_of_nonneg_left hC.le (by positivity) (pow_le_pow_right₀ h (Nat.le_succ _))
  have ha' := (le_abs_self _).trans (hT t h) |>.trans hcd
  rw [add_div,add_div]
  linarith [show (0:ℝ) ≤ 1 / t^d by positivity]

theorem finite_of_tail_bound {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {Y : X → ℝ≥0∞} {B : ℝ} (hd : 1 ≤ d)
    (h : ∀ t : ℝ, 0 ≤ t → μ.real {x | ENNReal.ofReal t < Y x} ≤ B / (max 1 t)^d) :
    ∀ᵐ x ∂μ, Y x < ∞ := by
  rw [ae_iff]
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  refine le_antisymm ?_ measureReal_nonneg
  have hh : Tendsto (fun t : ℝ => B / t^d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (show d ≠ 0 by omega))
  apply ge_of_tendsto hh
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have ht' := h t (zero_le_one.trans ht)
  rw [max_eq_right ht] at ht'
  apply le_trans _ ht'
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  exact lt_of_lt_of_le ENNReal.ofReal_lt_top (le_of_not_gt hx)

theorem limit_finite_of_tails {α B : ℝ} (hd : 1 ≤ d)
    (μ : Measure (Quotient (cosetRel d N))) [IsProbabilityMeasure μ]
    (hb : ∀ᶠ T in (atTop : Filter ℝ), ∀ t : ℝ, 0 ≤ t →
      tail A (α*T) T t ≤ B / (max 1 t)^d)
    (hl : ∀ t : ℝ, 0 ≤ t → Tendsto (fun T => tail A (α*T) T t) atTop
      (𝓝 (μ.real {q | ENNReal.ofReal t < limitY A α q}))) :
    ∀ᵐ q ∂μ, limitY A α q < ∞ :=
  finite_of_tail_bound hd fun t ht =>
    le_of_tendsto (hl t ht) (hb.mono fun _ h => h t ht)

end SharpDistanceProfilesRationalPointsSpheres
