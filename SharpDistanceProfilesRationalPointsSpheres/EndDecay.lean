/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.EndFormula
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Cancellation of endpoint limits for each translated count and in mean square. -/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

open scoped Interval
open intervalIntegral
variable {F : ℝ → X → ℝ} (hm : Measurable (Function.uncurry F))
    (hb : ∀ l u : ℝ, ∃ B : ℝ, ∀ t ∈ Icc l u, ∀ x, ‖F t x‖ ≤ B)
include hm hb
variable (ν : Measure Y) [IsProbabilityMeasure ν]
    {b : Y → X → X} (hc : Measurable (Function.uncurry b))
    {s w : Y → ℝ} (hs : Measurable s) (hw : Measurable w)
    {R K : ℝ} (hr : 0 < R) (hk : 0 < K)
    (hu : ∀ᵐ y ∂ν, |s y| ≤ R ∧ |w y| ≤ K)
    (hw1 : (∫ y, w y ∂ν) = 1)
    (he : ∀ t x, (∫ y, F t (b y x) ∂ν) = ∫ y, w y * F (t - s y) x ∂ν)
include hc hs hw hu hw1 he
local notation "W" T:max S:max x:max => (∫ t in T..S, F t x)
local notation "err" T:max S:max x:max => ((∫ y, W T S (b y x) ∂ν) - W T S x)

theorem end_decay (μ : Measure X) [IsProbabilityMeasure μ]
    (hl : ∀ x, ∃ c, Tendsto (fun t => F t x) atTop (𝓝 c))
    {B : ℝ} (hp : 0 < B) (hB : ∀ᶠ t in atTop, ∀ x, ‖F t x‖ ≤ B) :
    (∀ x, Tendsto (fun p : ℝ × ℝ => err p.1 p.2 x) ((atTop : Filter ℝ) ×ˢ (atTop : Filter ℝ)) (𝓝 0)) ∧
    Tendsto (fun p : ℝ × ℝ => ∫ x, (err p.1 p.2 x)^2 ∂μ) ((atTop : Filter ℝ) ×ˢ (atTop : Filter ℝ)) (𝓝 0) := by
  let Z := fun (p : ℝ × ℝ) x y => w y * (W p.2 (p.2-s y) x - W p.1 (p.1-s y) x)
  have hz (p : ℝ × ℝ) (x : X) : Measurable (Z p x) := by
    have H (T : ℝ) := (continuous_primitive (log_interval hm hb x) T).measurable.comp
      ((measurable_const (a := T)).sub hs)
    exact hw.mul ((H _).sub (H _))
  obtain ⟨L,hL⟩ := eventually_atTop.1 hB
  have hZ : ∀ᶠ p : ℝ × ℝ in ((atTop : Filter ℝ) ×ˢ (atTop : Filter ℝ)), ∀ x, ∀ᵐ y ∂ν, ‖Z p x y‖ ≤ K*(B*R+B*R) := by
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (L+R)),
      tendsto_snd.eventually (eventually_ge_atTop (L+R))] with p ht hu'
    intro x
    filter_upwards [hu] with y hy
    have H (t : ℝ) (ht : L+R ≤ t) : ‖W t (t-s y) x‖ ≤ B*R := by
      apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) ?_)
      · rw [show t-s y-t = -s y by ring,abs_neg]
        exact mul_le_mul_of_nonneg_left hy.1 hp.le
      intro u huv
      exact hL u (le_trans (le_min (by linarith [abs_nonneg (s y),hy.1])
        (by linarith [(abs_le.mp hy.1).2])) huv.1.le) x
    unfold Z
    rw [norm_mul]
    exact mul_le_mul ((Real.norm_eq_abs _).trans_le hy.2)
      ((norm_sub_le _ _).trans (add_le_add (H _ hu') (H _ ht)))
      (norm_nonneg _) ((abs_nonneg _).trans hy.2)
  have h1 (x : X) : Tendsto (fun p : ℝ × ℝ => err p.1 p.2 x) ((atTop : Filter ℝ) ×ˢ (atTop : Filter ℝ)) (𝓝 0) := by
    obtain ⟨c,hc'⟩ := hl x
    simp_rw [end_formula hm hb ν hc hs hw hu hw1 he]
    have H := tendsto_integral_filter_of_dominated_convergence
      (μ := ν) (F := fun p => Z p x) (f := fun _ => (0 : ℝ))
      (fun _ => K*(B*R+B*R))
      (Eventually.of_forall fun p => (hz p x).aestronglyMeasurable)
      (hZ.mono fun _ h => h x) (integrable_const _) (ae_of_all _ fun y => by
        have e := end_limit hc' (log_interval hm hb x) (s y)
        simpa only [sub_self,mul_zero] using!
          (((e.comp (tendsto_snd (f := (atTop : Filter ℝ)))).sub (e.comp tendsto_fst)).const_mul (w y)))
    simpa only [integral_zero] using H
  refine ⟨h1,?_⟩
  have h2 (p : ℝ × ℝ) : Measurable (fun x => (err p.1 p.2 x)^2) := by
    have m := (log_bounded hm hb p.1 p.2).1
    exact (((m.comp hc).stronglyMeasurable.integral_prod_left'.measurable).sub m).pow_const _
  have h3 : ∀ᶠ p : ℝ × ℝ in ((atTop : Filter ℝ) ×ˢ (atTop : Filter ℝ)), ∀ᵐ x ∂μ, ‖(err p.1 p.2 x)^2‖ ≤ (K*(B*R+B*R))^2 := by
    filter_upwards [hZ] with p h
    refine ae_of_all _ fun x => ?_
    rw [norm_pow,end_formula hm hb ν hc hs hw hu hw1 he]
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa using MeasureTheory.norm_integral_le_of_norm_le_const (h x)
  have H := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (F := fun p : ℝ × ℝ => fun x => (err p.1 p.2 x)^2) (f := fun _ => (0 : ℝ))
    (fun _ => (K*(B*R+B*R))^2)
    (Eventually.of_forall fun p => (h2 p).aestronglyMeasurable)
    h3 (integrable_const _) (ae_of_all _ fun x => by simpa using (h1 x).pow 2)
  simpa using H

end SharpDistanceProfilesRationalPointsSpheres
