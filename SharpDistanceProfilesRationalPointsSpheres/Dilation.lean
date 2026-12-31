/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Signal

/-!
# Cancellation of profiles at two heights

At sufficiently high levels only centers below both lower cutoffs
can contribute when the fraction is positive. At fraction zero
the flags agree on all the common centers.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


theorem profile_dilation (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {α : ℝ} (hα : α ∈ Ico (0:ℝ) 1) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ T : ℝ, 0 < T → ∀ t : ℝ, M ≤ t →
      tailSum A (α*T) T t = 2^d * tailSum A (α*(4*T)) (4*T) (2*t) := by
  obtain ⟨R,hR,hr⟩ := uniform_ray hd hN ha (finite_orbits d hN) hα
  let M := max (max 1 R) (R / Real.sqrt α)
  have hM : 1 ≤ M := le_max_of_le_left (le_max_left _ _)
  refine ⟨M,hM,?_⟩
  intro T hT t ht
  have ht' := zero_lt_one.trans_le (hM.trans ht)
  have h4 : 0 < 4*T := by positivity
  have hr' (v : primitive d) := hr v α ⟨hα.1,le_rfl⟩
  have he (v : primitive d) :
      2*t*Real.sqrt (height v/(4*T)) = t*Real.sqrt (height v/T) := by
    rw [Real.sqrt_div (ht_pos v).le,Real.sqrt_div (ht_pos v).le,Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
    field_simp
  rw [tail_as_sum,tail_as_sum,Finset.mul_sum,mul_div_cancel_right₀ α hT.ne',
    mul_div_cancel_right₀ α h4.ne']
  simp_rw [he]
  let s := (finite_section (d := d) T).toFinset
  let S := (finite_section (d := d) (4*T)).toFinset
  have hsub : s ⊆ S := by
    simp only [s,S,Finset.subset_iff,Finite.mem_toFinset,mem_ofPred_eq]
    exact fun v hv => le_trans hv (by linarith)
  refine Eq.trans (b := ∑ v ∈ s, (2:ℝ)^d * ((height v * (4*T))^(-(d:ℝ)/2) *
    radialVolume d (spectrum A v) α (inWindow A (α*(4*T)) (4*T) v)
      (t * Real.sqrt (height v/T)))) (Finset.sum_congr rfl ?_) (Finset.sum_subset hsub ?_)
  · intro v hv
    have hh : height v ≤ T := (finite_section T).mem_toFinset.mp hv
    have h4' : height v ≤ 4*T := by linarith
    have heq : radialVolume d (spectrum A v) α (inWindow A (α*T) T v)
        (t * Real.sqrt (height v/T)) =
        radialVolume d (spectrum A v) α (inWindow A (α*(4*T)) (4*T) v)
        (t * Real.sqrt (height v/T)) := by
      rcases hα.1.eq_or_lt with hz|hp
      · simp [← hz,inWindow,hh,h4']
      by_cases hu : height v < α*T
      · have hu' : height v < α*(4*T) := by nlinarith
        simp [inWindow,hu.not_ge,hu'.not_ge]
      have hx : R ≤ t * Real.sqrt (height v/T) := calc
        R ≤ t * Real.sqrt α := (div_le_iff₀ (Real.sqrt_pos.2 hp)).1 ((le_max_right _ _).trans ht)
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt ((le_div_iff₀ hT).2 (le_of_not_gt hu))) ht'.le
      rw [radialVolume_vanish (hr' v) hR _ hx,radialVolume_vanish (hr' v) hR _ hx]
    rw [heq,root_factor v hT,root_factor v h4,Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num,mul_pow,mul_inv]
    field_simp
  · intro v _ hv
    have hh : T < height v := lt_of_not_ge (fun h => hv ((finite_section T).mem_toFinset.mpr h))
    have hs : 1 ≤ Real.sqrt (height v/T) := by
      simpa using Real.sqrt_le_sqrt ((one_le_div hT).2 hh.le)
    have hx : R ≤ t * Real.sqrt (height v/T) :=
      ((le_max_of_le_left (le_max_right _ _)).trans ht).trans (le_mul_of_one_le_right ht'.le hs)
    rw [radialVolume_vanish (hr' v) hR _ hx,mul_zero,mul_zero]

end SharpDistanceProfilesRationalPointsSpheres
