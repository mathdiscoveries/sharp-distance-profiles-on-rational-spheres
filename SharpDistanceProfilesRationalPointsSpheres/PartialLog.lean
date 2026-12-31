/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.LogSection
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Partial summation on a finite height section, in logarithmic coordinates. -/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

theorem section_by_parts (i : Set (primitive d)) {T : ℝ} (hT : 0 ≤ T) :
    logSection i (Real.exp T) = scaledCount i (Real.exp T) +
      d * ∫ t in (0:ℝ)..T, scaledCount i (Real.exp t) := by
  let s := (finite_section (d := d) (Real.exp T)).toFinset.filter (· ∈ i)
  let F := fun v : primitive d => (Ici (Real.log (height v))).indicator
    (fun t => Real.exp (-(d:ℝ)*t))
  have ee (t : ℝ) : Real.exp (-(d:ℝ)*t) = (Real.exp t ^ d)⁻¹ := by
    rw [neg_mul,Real.exp_neg,Real.exp_nat_mul]
  have hs (t : ℝ) (ht : t ≤ T) : scaledCount i (Real.exp t) = ∑ v ∈ s, F v t := by
    have h : (s.filter fun v => Real.log (height v) ≤ t).card =
        {v ∈ i | height v ≤ Real.exp t}.ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext v
      simp only [s,Finset.mem_coe,Finset.mem_filter,Finite.mem_toFinset,mem_ofPred_eq,
        Real.log_le_iff_le_exp (ht_pos v)]
      exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.trans (Real.exp_le_exp.mpr ht),h.1⟩,h.2⟩⟩
    unfold scaledCount
    rw [← h,div_eq_mul_inv,← nsmul_eq_mul,← Finset.sum_const,Finset.sum_filter]
    simp only [F,Set.indicator,mem_Ici,ee]
  have hF (v : primitive d) : IntegrableOn (F v) (Ioc 0 T) :=
    ((show Continuous (fun t => Real.exp (-(d:ℝ)*t)) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).indicator measurableSet_Ici
  have hE : (fun t => scaledCount i (Real.exp t)) =ᵐ[volume.restrict (Ioc 0 T)]
      (fun t => ∑ v ∈ s, F v t) := (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hs t ht.2
  rw [intervalIntegral.integral_of_le hT, integral_congr_ae hE,
    integral_finsetSum _ fun v _ => hF v, hs T le_rfl,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr (show _ = s from rfl) fun v hv => ?_
  have hx : height v ≤ Real.exp T := (finite_section _).mem_toFinset.mp (Finset.mem_filter.mp hv).1
  have hl := (Real.log_le_iff_le_exp (ht_pos v)).2 hx
  have h0 := Real.log_nonneg (ht_one v)
  have he : Ioc 0 T ∩ Ici (Real.log (height v)) =ᵐ[volume] Ioc (Real.log (height v)) T := by
    refine (Filter.EventuallyEqSet.inter .rfl Ioi_ae_eq_Ici.symm).trans ?_
    exact EventuallyEq.of_eq (by ext t; exact ⟨fun h => ⟨h.2,h.1.2⟩,
      fun h => ⟨⟨h0.trans_lt h.1,h.2⟩,h.1⟩⟩)
  unfold F
  rw [indicator_of_mem (show T ∈ Ici (Real.log (height v)) from hl),
    setIntegral_indicator measurableSet_Ici,setIntegral_congr_set he,
    ← intervalIntegral.integral_of_le hl]
  have hi := intervalIntegral.mul_integral_comp_mul_left (f := Real.exp)
    (a := Real.log (height v)) (b := T) (-(d:ℝ))
  rw [integral_exp,ee,ee,Real.exp_log (ht_pos v)] at hi
  rw [ee]
  linarith

end SharpDistanceProfilesRationalPointsSpheres
