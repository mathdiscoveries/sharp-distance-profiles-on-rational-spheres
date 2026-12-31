/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.RadialIdentity
public import SharpDistanceProfilesRationalPointsSpheres.Subcritical

/-!
# Integrating a rescaled profile tail

At positive level u the power variable changes a superlevel condition
into an interval in u. Its length gives the moment with the height factor.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


theorem power_levels (d : ℕ) {B : Set ℕ} {β R p c : ℝ} (hr : Ici R ⊆ radial B β)
    (hR : 0 ≤ R) (hp : 0 < p) (hc : 0 < c) (e : Prop) :
    IntegrableOn (fun u : ℝ => radialVolume d B β e (u ^ p⁻¹ * c)) (Ioi 0) ∧
    (∫ u in Ioi (0:ℝ), radialVolume d B β e (u ^ p⁻¹ * c)) =
      radialMoment d B β e p / c ^ p := by
  let g := fun r : ℝ => (profile B β e r / c)^p
  let F := fun u r : ℝ => if u < g r then r^(d-1) else 0
  have h0 (r : ℝ) : 0 ≤ profile B β e r := Metric.infDist_nonneg
  have hg : Continuous g := ((profile_continuous B β e).div_const c).rpow_const
    fun _ => Or.inr hp.le
  have hf : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ici (0:ℝ)))) := by
    let S := {z : ℝ × ℝ | z.1 < g z.2}
    have hm : MeasurableSet S := (isOpen_lt continuous_fst (hg.comp continuous_snd)).measurableSet
    have hi : IntegrableOn (fun r : ℝ => r^(d-1)) (Icc 0 R) :=
      (continuous_id.pow _).integrableOn_Icc
    have hj : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc 0 ((R/c)^p)) :=
      continuous_const.integrableOn_Icc
    have hprod := Integrable.mul_prod hj hi
    simp only [one_mul] at hprod
    rw [Measure.prod_restrict] at hprod ⊢
    change Integrable (S.indicator fun z : ℝ × ℝ => z.2^(d-1)) _
    apply (integrable_indicator_iff hm).mpr
    rw [IntegrableOn,Measure.restrict_restrict hm]
    refine hprod.mono_measure (Measure.restrict_mono ?_ le_rfl)
    rintro ⟨u,r⟩ ⟨hlt,hu,hx⟩
    change u < (profile B β e r / c)^p at hlt
    change 0 < u at hu
    refine ⟨⟨hu.le,hlt.le.trans (Real.rpow_le_rpow (div_nonneg (h0 r) hc.le)
      (div_le_div_of_nonneg_right (profile_bound hr hR e hx) hc.le) hp.le)⟩,hx,le_of_not_gt ?_⟩
    intro h
    rw [profile_zero e (hr h.le),zero_div,Real.zero_rpow hp.ne'] at hlt
    exact hu.not_ge hlt.le
  have he : (fun u : ℝ => radialVolume d B β e (u ^ p⁻¹ * c))
      =ᵐ[volume.restrict (Ioi (0:ℝ))] fun u => d * kappa d * ∫ r in Ici (0:ℝ), F u r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hm : MeasurableSet {r | u < g r} := (isOpen_lt continuous_const hg).measurableSet
    change _ = _ * ∫ r in Ici (0:ℝ), {r | u < g r}.indicator (fun r : ℝ => r^(d-1)) r
    rw [setIntegral_indicator hm,radialVolume]
    have hiff (r : ℝ) : u < g r ↔ u ^ p⁻¹ * c < profile B β e r := by
      rw [← lt_div_iff₀ hc, Real.rpow_inv_lt_iff_of_pos (mem_Ioi.mp hu).le
        (div_nonneg (h0 r) hc.le) hp]
    simp_rw [hiff]
    rfl
  refine ⟨(hf.integral_prod_left.const_mul _).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul,integral_integral_swap (f := F) hf]
  have hh (r : ℝ) : (∫ u in Ioi (0:ℝ), F u r) =
      (r^(d-1) * profile B β e r ^ p) / c ^ p := by
    have hgr : 0 ≤ g r := Real.rpow_nonneg (div_nonneg (h0 r) hc.le) _
    change (∫ u in Ioi (0:ℝ), (Iio (g r)).indicator (fun _ => r^(d-1)) u) = _
    rw [setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,setIntegral_const,
      Real.volume_real_Ioo_of_le hgr,sub_zero,smul_eq_mul]
    unfold g
    rw [Real.div_rpow (h0 r) hc.le]
    ring
  simp_rw [hh]
  rw [integral_div,radialMoment,mul_div_assoc]

end SharpDistanceProfilesRationalPointsSpheres
