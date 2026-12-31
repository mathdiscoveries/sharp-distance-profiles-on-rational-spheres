/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Endpoints
public import SharpDistanceProfilesRationalPointsSpheres.Weights

/-!
# Uniform control of the volume between two tail levels

Each relevant distance is realized at one of finitely many endpoints.
For each endpoint the distance band lies in two intervals of the same length.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


variable {B : Set ℕ} {β R s t : ℝ}

theorem band_length (hr : Ici R ⊆ radial B β) (hR : 0 ≤ R)
    (e : Prop) {m : ℕ} (hm : (2*R)^2 < m) (hs : 0 ≤ s) (hst : s ≤ t) :
    volume.real ({r | 0 ≤ r ∧ s < profile B β e r} \
      {r | 0 ≤ r ∧ t < profile B β e r}) ≤ (↑(1+m+m : ℕ) : ℝ) * (2*(t-s)) := by
  obtain ⟨P,hP,he⟩ := profile_endpoints hr hR e hm
  let U := fun q : ℝ => Icc (q-t) (q-s) ∪ Icc (q+s) (q+t)
  have hc : IsCompact (⋃ q ∈ P, U q) :=
    P.finite_toSet.isCompact_biUnion fun q _ => isCompact_Icc.union isCompact_Icc
  refine (measureReal_mono ?_ hc.measure_lt_top.ne).trans
    ((measureReal_biUnion_finset_le P U).trans ?_)
  · rintro r ⟨⟨hr0,hp⟩,hn⟩
    have ht : profile B β e r ≤ t := le_of_not_gt fun h => hn ⟨hr0,h⟩
    obtain ⟨q,hq,hd⟩ := he r hr0 (hs.trans_lt hp)
    refine mem_iUnion₂.mpr ⟨q,hq,?_⟩
    rw [hd] at ht hp
    rcases le_total r q with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at ht hp
      exact Or.inl ⟨by linarith,by linarith⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at ht hp
      exact Or.inr ⟨by linarith,by linarith⟩
  · calc
      _ ≤ ∑ _q ∈ P, 2*(t-s) := by
        apply Finset.sum_le_sum
        intro q _
        apply (measureReal_union_le _ _).trans
        rw [Real.volume_real_Icc_of_le (by linarith),Real.volume_real_Icc_of_le (by linarith)]
        linarith
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hP) (by linarith)

/-- The Lipschitz constant in the radial variable depends only on the dimension
and the common support bound. -/
theorem volume_shift (d : ℕ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Set ℕ) (β : ℝ), Ici R ⊆ radial B β →
      ∀ (e : Prop) (s t : ℝ), 0 ≤ s → s ≤ t →
        radialVolume d B β e s - radialVolume d B β e t ≤ C * (t-s) := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((2*R)^2)
  have hk := kappa_pos d
  refine ⟨d * kappa d * R^(d-1) * (↑(1+m+m : ℕ) : ℝ) * 2,by positivity,?_⟩
  intro B β hr e s t hs hst
  let U := fun a : ℝ => {r | 0 ≤ r ∧ a < profile B β e r}
  have hme : ∀ a, MeasurableSet (U a) := fun a =>
    measurableSet_Ici.inter (measurableSet_lt measurable_const (profile_continuous B β e).measurable)
  have hin : U t ⊆ U s := fun _ h => ⟨h.1,hst.trans_lt h.2⟩
  have hsub : U s \ U t ⊆ Icc (0:ℝ) R := by
    rintro x ⟨⟨hx,hy⟩,_⟩
    exact ⟨hx,le_of_not_gt fun hg => hy.not_ge ((profile_zero e (hr hg.le)).le.trans hs)⟩
  unfold radialVolume
  rw [← mul_sub,← setIntegral_sdiff (hme t) (superlevel_integrable d hr e hs) hin]
  calc
    _ ≤ d * kappa d * (R^(d-1) * volume.real (U s \ U t)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (le_abs_self _).trans
      rw [← Real.norm_eq_abs]
      apply norm_setIntegral_le_of_norm_le_const_ae
        ((measure_mono hsub).trans_lt isCompact_Icc.measure_lt_top)
      filter_upwards [ae_restrict_mem ((hme s).diff (hme t))] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hsub hx).1 _)]
      exact pow_le_pow_left₀ (hsub hx).1 (hsub hx).2 _
    _ ≤ d * kappa d * (R^(d-1) * ((↑(1+m+m : ℕ) : ℝ) * (2*(t-s)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (band_length hr hR e hm hs hst) (by positivity)) (by positivity)
    _ = _ := by ring

end SharpDistanceProfilesRationalPointsSpheres
