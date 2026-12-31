/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Weights
public import SharpDistanceProfilesRationalPointsSpheres.FiniteOrbits
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Convergence of the height-truncated coefficients

When the center is eventually present it is already present throughout
the truncation. Extra centers at positive fractions can only reduce the moment.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology

theorem truncated_limit (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {α p : ℝ} (hα : α ∈ Ico (0:ℝ) 1) (hp : (d:ℝ) < p) :
    Tendsto (fun T : ℝ => ∑ v ∈ (finite_section (d := d) T).toFinset,
      height v ^ (-((d:ℝ)+p)/2) *
        radialMoment d (spectrum A v) α (inWindow A (α*T) T v) p)
      atTop (𝓝 (∑' v, weight A α p v)) := by
  let F := fun T : ℝ => fun v : primitive d => if height v ≤ T then
    height v ^ (-((d:ℝ)+p)/2) * radialMoment d (spectrum A v) α (inWindow A (α*T) T v) p
    else 0
  have hp0 := lt_of_le_of_lt (Nat.cast_nonneg d) hp
  have hl (v : primitive d) : Tendsto (fun T => F T v) atTop (𝓝 (weight A α p v)) := by
    apply tendsto_const_nhds.congr'
    have he : ∀ᶠ T in (atTop : Filter ℝ), α*T ≤ height v ↔ α = 0 := by
      rcases hα.1.eq_or_lt with h|h
      · exact Eventually.of_forall fun T => by simp [← h,(ht_pos v).le]
      filter_upwards [eventually_gt_atTop (height v / α)] with T hT
      have hx := (div_lt_iff₀ h).mp hT
      rw [mul_comm] at hx
      simp [hx.not_ge,h.ne']
    filter_upwards [he,eventually_ge_atTop (height v)] with T h hT
    simp [F,weight,inWindow,hT,h]
  have hb (T : ℝ) (v : primitive d) : ‖F T v‖ ≤ weight A α p v := by
    by_cases h : height v ≤ T
    · have hj := radialMoment_pos hd hN ha hα hp0 v (inWindow A (α*T) T v)
      have hv := ht_pos v
      unfold F
      rw [ite_eq_left h,Real.norm_eq_abs,abs_of_pos (by positivity),weight]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      obtain ⟨R,_,hr⟩ := radial_ray hd hN ha v hα
      have hx := hr α ⟨hα.1,le_rfl⟩
      have hi : allowed A v ∧ α = 0 → inWindow A (α*T) T v := by
        rintro ⟨ha',he⟩
        exact ⟨ha',by simpa [he] using hv.le,h⟩
      unfold radialMoment
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (kappa_pos d).le)
      refine setIntegral_mono_on (moment_integrable d hx _ hp0) (moment_integrable d hx _ hp0)
        measurableSet_Ici fun r hr' => ?_
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow Metric.infDist_nonneg
        (profile_antitone hx hi r) hp0.le) (pow_nonneg (mem_Ici.mp hr') _)
    · simpa [F,h] using (weight_pos hd hN ha hα hp0 v).le
  have hs := (supercritical_coefficient hd hN ha (finite_orbits d hN) hα hp).1
  refine (tendsto_tsum_of_dominated_convergence (f := F) hs hl
    (Eventually.of_forall hb)).congr' (Eventually.of_forall fun T => ?_)
  rw [tsum_eq_sum (s := (finite_section (d := d) T).toFinset)]
  · apply Finset.sum_congr rfl
    intro v hv
    exact ite_eq_left ((finite_section (d := d) T).mem_toFinset.mp hv)
  · intro v hv
    exact ite_eq_right (fun h => hv ((finite_section (d := d) T).mem_toFinset.mpr h))

end SharpDistanceProfilesRationalPointsSpheres
