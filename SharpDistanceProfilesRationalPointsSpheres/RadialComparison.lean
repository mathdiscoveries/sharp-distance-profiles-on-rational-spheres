/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.RadialIdentity
public import SharpDistanceProfilesRationalPointsSpheres.Gaps

/-!
# Strict comparison of radial moments

For profiles ordered pointwise as in radial_order, strict inequality at a
positive radius persists on an interval by continuity and makes the weighted
integral inequality strict. The two flags here can differ, as required for
comparing positive fractions with cumulative sampling.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

variable {α β p : ℝ} {B : Set ℕ} {e f : Prop}

theorem radial_order (hd : 1 ≤ d) (hp : 0 < p) {R : ℝ} (hr : Ici R ⊆ radial B β)
    (ha : 0 ≤ α) (hab : α ≤ β) (hle : ∀ r, profile B α e r ≤ profile B β f r) :
    radialMoment d B α e p ≤ radialMoment d B β f p ∧
    ((∃ r, 0 < r ∧ profile B α e r < profile B β f r) →
      radialMoment d B α e p < radialMoment d B β f p) := by
  let F := fun (γ : ℝ) (a : Prop) (r : ℝ) => r ^ (d-1) * profile B γ a r ^ p
  have hi := moment_integrable d (hr.trans (radial_subset ha hab)) e hp
  have hj := moment_integrable d hr f hp
  have he : ∀ r : ℝ, 0 ≤ r → F α e r ≤ F β f r :=
    fun r h => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow Metric.infDist_nonneg (hle r) hp.le) (pow_nonneg h _)
  have hc : 0 < (d:ℝ) * kappa d := mul_pos (by positivity) (kappa_pos d)
  refine ⟨mul_le_mul_of_nonneg_left (setIntegral_mono_on hi hj measurableSet_Ici he) hc.le,?_⟩
  rintro ⟨r,hr0,hr'⟩
  have hcont (γ : ℝ) (a : Prop) : Continuous (F γ a) :=
    (continuous_id.pow (d-1)).mul ((profile_continuous B γ a).rpow_const (fun _ => Or.inr hp.le))
  have ho : IsOpen ({x | F α e x < F β f x} ∩ Ioi 0) :=
    (isOpen_lt (hcont α e) (hcont β f)).inter isOpen_Ioi
  have hs : F α e r < F β f r := mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow Metric.infDist_nonneg hr' hp) (pow_pos hr0 _)
  have hn : 0 ≤ᵐ[volume.restrict (Ici (0:ℝ))] fun x => F β f x - F α e x := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    exact sub_nonneg.mpr (he x hx)
  apply mul_lt_mul_of_pos_left _ hc
  rw [← sub_pos, ← integral_sub hj hi]
  apply (setIntegral_pos_iff_support_of_nonneg_ae hn (Integrable.sub hj hi)).mpr
  exact lt_of_lt_of_le (ho.measure_pos volume ⟨r,hs,hr0⟩)
    (measure_mono fun x hx => ⟨ne_of_gt (sub_pos.mpr hx.1),(mem_Ioi.mp hx.2).le⟩)

theorem center_gap (v : primitive d) {R : ℝ} (hr : Ici R ⊆ radial (spectrum A v) β) :
    ∃ r : ℝ, 0 < r ∧ profile (spectrum A v) 0 True r < profile (spectrum A v) β False r := by
  refine ⟨1/4,by norm_num,?_⟩
  simp only [profile,ite_true,ite_false]
  have h : Metric.infDist (1/4 : ℝ) (insert 0 (radial (spectrum A v) 0)) ≤ 1/4 := by
    apply (Metric.infDist_le_dist_of_mem (mem_insert 0 _)).trans
    norm_num [Real.dist_eq]
  refine lt_of_le_of_lt h (lt_of_lt_of_le (b := 3/4) (by norm_num) ?_)
  apply (Metric.le_infDist ⟨R,hr self_mem_Ici⟩).mpr
  rintro r ⟨n,hn,hlo,_⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn.1)
  have h1 : 1 ≤ Real.sqrt (2 * (n:ℝ)) := Real.one_le_sqrt.mpr (by linarith)
  rw [Real.dist_eq,abs_sub_comm]
  exact le_trans (by linarith : 3/4 ≤ r - 1/4) (le_abs_self _)

theorem fixed_orbit_integral (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    (v : primitive d) (hα : α ∈ Ico (0:ℝ) 1) :
    (∫ s in Ici (0:ℝ), kernelTerm A α (if α = 0 then 0 else ∞) v s) =
      radialMoment d (spectrum A v) α (allowed A v ∧ α = 0) d / d := by
  obtain ⟨R,hR,hr⟩ := radial_ray hd hN ha v hα
  rw [← radial_identity hd (hr α ⟨hα.1,le_rfl⟩) hR]
  apply integral_congr_ae
  filter_upwards with s
  by_cases h : α = 0
  · simp [kernelTerm,h]
  · simp [kernelTerm,h]

end SharpDistanceProfilesRationalPointsSpheres
