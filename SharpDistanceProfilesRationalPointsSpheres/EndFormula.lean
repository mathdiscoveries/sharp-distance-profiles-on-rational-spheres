/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.LogInterval

/-! The defect of the logarithmic integral depends only on its two endpoints. -/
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

theorem end_formula (T S : ℝ) (x : X) :
    err T S x = ∫ y, w y * (W S (S-s y) x - W T (T-s y) x) ∂ν := by
  have hx := hc.comp (measurable_id.prodMk (measurable_const (a := x)))
  have m : Measurable (Function.uncurry (fun t y => F t (b y x))) :=
    hm.comp (measurable_fst.prodMk (hx.comp measurable_snd))
  have m' : Measurable (Function.uncurry (fun t y => w y * F (t-s y) x)) :=
    (hw.comp measurable_snd).mul (hm.comp
      ((measurable_fst.sub (hs.comp measurable_snd)).prodMk measurable_const))
  obtain ⟨B,hB⟩ := hb (min T S - R) (max T S + R)
  have h : ∀ t ∈ Ι T S, ∀ᵐ y ∂ν, ‖w y * F (t-s y) x‖ ≤ K*B := by
    intro t ht
    filter_upwards [hu] with y hy
    rw [norm_mul]
    have h₁ : min T S < t := ht.1
    have h₂ : t ≤ max T S := ht.2
    obtain ⟨hl,hh⟩ := abs_le.mp hy.1
    exact mul_le_mul ((Real.norm_eq_abs _).trans_le hy.2) (hB (t-s y) ⟨by linarith,by linarith⟩ x)
      (norm_nonneg _) ((abs_nonneg _).trans hy.2)
  have hw' : Integrable w ν :=
    (integrable_const K).mono' hw.aestronglyMeasurable
      (hu.mono fun y hy => (Real.norm_eq_abs _).trans_le hy.2)
  have hi := log_interval hm hb x
  have h' : Integrable (fun y => ∫ t in T..S, w y * F (t-s y) x) ν := by
    unfold intervalIntegral
    have ha (a b : ℝ) (hu' : Ioc a b ⊆ Ι T S) :
        Integrable (fun y => ∫ t in Ioc a b, w y * F (t-s y) x) ν := by
      have hp : Integrable (Function.uncurry (fun t y => w y * F (t-s y) x))
          ((volume.restrict (Ioc a b)).prod ν) := by
        apply (integrable_const (K*B)).mono' m'.aestronglyMeasurable
        rw [Measure.ae_prod_iff_ae_ae (measurableSet_le m'.norm measurable_const)]
        exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => h t (hu' ht)
      exact hp.integral_prod_right
    exact (ha T S (fun _ h => ⟨lt_of_le_of_lt (min_le_left _ _) h.1,h.2.trans (le_max_right _ _)⟩)).sub
      (ha S T (fun _ h => ⟨lt_of_le_of_lt (min_le_right _ _) h.1,h.2.trans (le_max_left _ _)⟩))
  obtain ⟨C,hC⟩ := hb (min T S) (max T S)
  rw [log_swap ν m T S (B := C) (fun t ht => ae_of_all _ fun y => hC t ⟨ht.1.le,ht.2⟩ _)]
  simp_rw [he]
  rw [← log_swap ν m' T S h]
  have eq : (∫ y, w y * W T S x ∂ν) = W T S x := by rw [MeasureTheory.integral_mul_const,hw1,one_mul]
  conv_lhs => rhs; rw [← eq]
  rw [← integral_sub h' (hw'.mul_const _)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right
    (fun t => F t x),← mul_sub]
  congr 1
  linarith [intervalIntegral.integral_add_adjacent_intervals (hi T S) (hi S (S-s y)),
    intervalIntegral.integral_add_adjacent_intervals (hi T (T-s y)) (hi (T-s y) (S-s y))]

end SharpDistanceProfilesRationalPointsSpheres
