/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Weights
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exchanging the level and radius integrals

For a fixed center flag the integral defining the coefficient is the radial
moment of order d divided by d. The two integrations can be interchanged
because the relevant region in the nonnegative quadrant lies in a bounded square.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

variable {B : Set ℕ} {β R : ℝ}

theorem rectangle_integrable (d : ℕ) (hr : Ici R ⊆ radial B β) (hR : 0 ≤ R) (e : Prop) :
    Integrable (Function.uncurry fun s r : ℝ =>
      if s < profile B β e r then s^(d-1) * r^(d-1) else 0)
      ((volume.restrict (Ici (0:ℝ))).prod (volume.restrict (Ici (0:ℝ)))) := by
  let S := {z : ℝ × ℝ | z.1 < profile B β e z.2}
  have hm : MeasurableSet S :=
    (isOpen_lt continuous_fst ((profile_continuous B β e).comp continuous_snd)).measurableSet
  have hi : IntegrableOn (fun s : ℝ => s^(d-1)) (Icc 0 R) :=
    (continuous_id.pow _).integrableOn_Icc
  have hp := Integrable.mul_prod hi hi
  rw [Measure.prod_restrict] at hp ⊢
  change Integrable (S.indicator fun z : ℝ × ℝ => z.1^(d-1) * z.2^(d-1)) _
  apply (integrable_indicator_iff hm).mpr
  rw [IntegrableOn,Measure.restrict_restrict hm]
  refine hp.mono_measure (Measure.restrict_mono ?_ le_rfl)
  rintro ⟨s,r⟩ ⟨hlt,hs,hx⟩
  change s < profile B β e r at hlt
  refine ⟨⟨hs,hlt.le.trans (profile_bound hr hR e hx)⟩,hx,le_of_not_gt ?_⟩
  intro h
  rw [profile_zero e (hr h.le)] at hlt
  exact hlt.not_ge hs

theorem level_integral (hd : 1 ≤ d) (a r : ℝ) (ha : 0 ≤ a) :
    (∫ s in Ici (0:ℝ), if s < a then s^(d-1) * r^(d-1) else 0) =
      a^d / d * r^(d-1) := by
  change (∫ s in Ici (0:ℝ), (Iio a).indicator (fun s : ℝ => s^(d-1) * r^(d-1)) s) = _
  rw [setIntegral_indicator measurableSet_Iio,Ici_inter_Iio,integral_mul_const,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha,integral_pow,
    Nat.sub_add_cancel hd, zero_pow (by omega : d ≠ 0), sub_zero]
  rw [← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hd]

theorem radial_identity (hd : 1 ≤ d) (hr : Ici R ⊆ radial B β) (hR : 0 ≤ R) (e : Prop) :
    (∫ s in Ici (0:ℝ), s^(d-1) * radialVolume d B β e s) =
      radialMoment d B β e d / d := by
  let F := fun s r : ℝ => if s < profile B β e r then s^(d-1) * r^(d-1) else 0
  have h (s : ℝ) : s^(d-1) * radialVolume d B β e s =
      d * kappa d * ∫ r in Ici (0:ℝ), F s r := by
    have hm : MeasurableSet {r | s < profile B β e r} :=
      (isOpen_lt continuous_const (profile_continuous _ _ _)).measurableSet
    change _ = _ * ∫ r in Ici (0:ℝ),
      {r | s < profile B β e r}.indicator (fun r : ℝ => s^(d-1) * r^(d-1)) r
    rw [setIntegral_indicator hm,integral_const_mul,radialVolume,mul_left_comm]
    rfl
  have he (r : ℝ) : (∫ s in Ici (0:ℝ), F s r) =
      (r^(d-1) * profile B β e r ^ (d:ℝ)) / d := by
    rw [Real.rpow_natCast]
    unfold F
    rw [level_integral hd (profile B β e r) r Metric.infDist_nonneg]
    ring
  simp_rw [h]
  rw [integral_const_mul,integral_integral_swap (f := F) (rectangle_integrable d hr hR e)]
  simp_rw [he]
  rw [integral_div,radialMoment,mul_div_assoc]

end SharpDistanceProfilesRationalPointsSpheres
