/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Overlap
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Extrema and integrability on a radial ray

Beyond the start of a ray the distance vanishes. On the complementary
compact interval it is continuous. For the tail integral the center
indicator can only turn on as the level increases, so the volume of the
strict superlevel set decreases weakly.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

variable {B : Set ℕ} {β R : ℝ}

theorem profile_continuous (B : Set ℕ) (β : ℝ) (e : Prop) :
    Continuous (profile B β e) := Metric.continuous_infDist_pt _

theorem profile_zero (e : Prop) {r : ℝ} (h : r ∈ radial B β) :
    profile B β e r = 0 := by
  apply Metric.infDist_zero_of_mem
  split
  · exact mem_insert_of_mem _ h
  · exact h

theorem profile_bound (hr : Ici R ⊆ radial B β) (hR : 0 ≤ R)
    (e : Prop) {r : ℝ} (h : 0 ≤ r) : profile B β e r ≤ R := by
  rcases le_total R r with he|he
  · rw [profile_zero e (hr he)]
    exact hR
  have hu : R ∈ (if e then insert 0 (radial B β) else radial B β) := by
    split
    · exact mem_insert_of_mem _ (hr self_mem_Ici)
    · exact hr self_mem_Ici
  refine (Metric.infDist_le_dist_of_mem hu).trans ?_
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr he)]
  linarith

theorem profile_peak (hr : Ici R ⊆ radial B β) (hR : 0 ≤ R) (e : Prop) :
    ∃ P, IsGreatest (profile B β e '' Ici 0) P := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hR)
    (profile_continuous B β e).continuousOn
  refine ⟨_,⟨x,hx.1,rfl⟩,?_⟩
  rintro _ ⟨r,h,rfl⟩
  rcases le_total r R with he|he
  · exact hm ⟨h,he⟩
  rw [profile_zero e (hr he)]
  exact Metric.infDist_nonneg

theorem superlevel_integrable (d : ℕ) (hr : Ici R ⊆ radial B β)
    (e : Prop) {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun r : ℝ => r ^ (d-1)) {r | 0 ≤ r ∧ s < profile B β e r} := by
  refine ((continuous_id.pow (d-1)).integrableOn_Icc (a := (0 : ℝ)) (b := R)).mono_set ?_
  rintro r ⟨h,h'⟩
  refine ⟨h,le_of_not_gt fun hlt => ?_⟩
  rw [profile_zero e (hr hlt.le)] at h'
  exact hs.not_gt h'

theorem integrable_ray_of_zero {f : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 R))
    (hz : ∀ x ≥ R, f x = 0) : IntegrableOn f (Ici 0) := by
  have ht : IntegrableOn f (Ici R) :=
    integrableOn_zero.congr_fun (fun x hx => (hz x hx).symm) measurableSet_Ici
  refine (hf.union ht).mono_set fun x hx => ?_
  exact (le_total x R).imp (fun h => ⟨hx,h⟩) id

theorem moment_integrable (d : ℕ) (hr : Ici R ⊆ radial B β)
    (e : Prop) {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun r : ℝ => r ^ (d-1) * profile B β e r ^ p) (Ici 0) := by
  apply integrable_ray_of_zero (R := R)
  · exact ((continuous_id.pow (d-1)).mul
      ((profile_continuous B β e).rpow_const (fun _ => Or.inr hp.le))).integrableOn_Icc
  intro x hx
  rw [profile_zero e (hr hx), Real.zero_rpow hp.ne', mul_zero]

theorem profile_antitone (hr : Ici R ⊆ radial B β)
    {e f : Prop} (hef : e → f) (r : ℝ) : profile B β f r ≤ profile B β e r := by
  by_cases he : e
  · simp [profile,he,hef he]
  by_cases hf : f
  · simp only [profile, ite_eq_left hf, ite_eq_right he]
    exact Metric.infDist_le_infDist_of_subset (subset_insert _ _) ⟨R, hr self_mem_Ici⟩
  simp [profile, he, hf]

theorem volume_antitone (d : ℕ) (hr : Ici R ⊆ radial B β)
    {e f : Prop} (hef : e → f) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    radialVolume d B β f t ≤ radialVolume d B β e s := by
  apply mul_le_mul_of_nonneg_left _ (by unfold kappa; positivity)
  refine setIntegral_mono_set (superlevel_integrable d hr e hs) ?_ ?_
  · have h : ∀ᵐ x : ℝ ∂volume.restrict (Ici (0 : ℝ)), 0 ≤ x :=
      ae_restrict_of_forall_mem measurableSet_Ici (fun _ hx => hx)
    filter_upwards [ae_mono (Measure.restrict_mono
      (show {r | 0 ≤ r ∧ s < profile B β e r} ⊆ Ici 0 from fun _ hx => hx.1)
      le_rfl) h] with r h'
    exact pow_nonneg h' _
  exact Eventually.of_forall fun r h => ⟨h.1,
    (hst.trans_lt h.2).trans_le (profile_antitone hr hef r)⟩

theorem kernel_integrable (v : primitive d) (lam : ℝ≥0∞)
    (hr : Ici R ⊆ radial (spectrum A v) β) (hR : 0 ≤ R) :
    IntegrableOn (kernelTerm A β lam v) (Ici 0) := by
  let E := fun s : ℝ => allowed A v ∧ lam ≤ ENNReal.ofReal (s^2)
  have ha : AntitoneOn (fun s => radialVolume d (spectrum A v) β (E s) s) (Icc 0 R) := by
    intro s hs t _ hst
    apply volume_antitone d hr _ hs.1 hst
    exact fun h => ⟨h.1,h.2.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hs.1 hst _))⟩
  apply integrable_ray_of_zero (R := R)
  · exact IntegrableOn.continuousOn_mul (continuous_id.pow (d-1)).continuousOn
      (ha.integrableOn_isCompact isCompact_Icc) isCompact_Icc
  intro s hs
  have he : {r | 0 ≤ r ∧ s < profile (spectrum A v) β (E s) r} = ∅ := by
    exact eq_empty_of_forall_notMem fun r h =>
      h.2.not_ge ((profile_bound hr hR _ h.1).trans hs)
  change s ^ (d-1) * radialVolume d (spectrum A v) β (E s) s = 0
  simp [radialVolume,he]

theorem profile_integrals (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    (v : primitive d) (β : ℝ) (hβ : β ∈ Ico (0 : ℝ) 1) :
    (∀ e : Prop,
      (∀ s : ℝ, 0 ≤ s → IntegrableOn (fun r : ℝ => r ^ (d-1))
        {r | 0 ≤ r ∧ s < profile (spectrum A v) β e r}) ∧
      ∀ p : ℝ, 0 < p → IntegrableOn
        (fun r : ℝ => r ^ (d-1) * profile (spectrum A v) β e r ^ p) (Ici 0)) ∧
    ∀ lam : ℝ≥0∞, IntegrableOn (kernelTerm A β lam v) (Ici 0) := by
  obtain ⟨R,hR,h⟩ := radial_ray hd hN ha v hβ
  have hr := h β ⟨hβ.1,le_rfl⟩
  exact ⟨fun e => ⟨fun _ => superlevel_integrable d hr e, fun _ => moment_integrable d hr e⟩,
    fun lam => kernel_integrable v lam hr hR⟩

end SharpDistanceProfilesRationalPointsSpheres
