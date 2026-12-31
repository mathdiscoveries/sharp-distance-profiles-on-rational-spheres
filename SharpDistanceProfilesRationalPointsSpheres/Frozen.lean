/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Signal

/-!
# Profiles with the limiting choice of center

Keep the height ceiling and the fixed fraction. Retain a center exactly
when it is allowed and the fraction is zero. This change affects only a
bounded interval of tail levels. The integral on the power scale at order d
is a finite sum with weights of degree minus d in the center heights.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


/-- Finite profile sum using the limiting flag in the definition of the weight. -/
def frozenSum (A : Set (Fin (d+2) → ZMod N)) (α T t : ℝ) : ℝ :=
  ∑ v ∈ (finite_section (d := d) T).toFinset, (height v * T)^(-(d:ℝ)/2) *
    radialVolume d (spectrum A v) α (allowed A v ∧ α = 0)
      (t * Real.sqrt (height v / T))

theorem frozen_high (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {α : ℝ} (hα : α ∈ Ico (0:ℝ) 1) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ T : ℝ, 0 < T → ∀ t : ℝ, M ≤ t →
      frozenSum A α T t = tailSum A (α*T) T t := by
  obtain ⟨R,hR,hr⟩ := uniform_ray hd hN ha (finite_orbits d hN) hα
  refine ⟨max 1 (R / Real.sqrt α),le_max_left _ _,?_⟩
  intro T hT t ht
  rw [frozenSum,tail_as_sum,mul_div_cancel_right₀ α hT.ne']
  refine Finset.sum_congr rfl fun v hv => ?_
  have hh : height v ≤ T := (finite_section T).mem_toFinset.mp hv
  have hu := ht_pos v
  rcases hα.1.eq_or_lt with hz|hp
  · simp [← hz,inWindow,hh,hu.le]
  by_cases h : height v < α*T
  · simp [inWindow,h.not_ge,hp.ne']
  have ht' := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
  have hx : R ≤ t * Real.sqrt (height v/T) := calc
    R ≤ t * Real.sqrt α := (div_le_iff₀ (Real.sqrt_pos.2 hp)).1 ((le_max_right _ _).trans ht)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt ((le_div_iff₀ hT).2 (le_of_not_gt h))) ht'.le
  have hr' := hr v α ⟨hα.1,le_rfl⟩
  rw [radialVolume_vanish hr' hR _ hx,radialVolume_vanish hr' hR _ hx]

theorem frozen_integral (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {α T : ℝ} (hα : α ∈ Ico (0:ℝ) 1) (hT : 0 < T) :
    IntegrableOn (fun u : ℝ => frozenSum A α T (u ^ (d:ℝ)⁻¹)) (Ioi 0) ∧
    (∫ u in Ioi (0:ℝ), frozenSum A α T (u ^ (d:ℝ)⁻¹)) =
      ∑ v ∈ (finite_section (d := d) T).toFinset, weight A α d v := by
  obtain ⟨R,hR,hr⟩ := uniform_ray hd hN ha (finite_orbits d hN) hα
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hv (v : primitive d) := power_levels d (hr v α ⟨hα.1,le_rfl⟩) hR hp
    (Real.sqrt_pos.2 (div_pos (ht_pos v) hT)) (allowed A v ∧ α = 0)
  unfold frozenSum
  constructor
  · exact integrable_finsetSum _ fun v _ => (hv v).1.const_mul _
  rw [integral_finsetSum _ (fun v _ => (hv v).1.const_mul _)]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hh := ht_pos v
  rw [integral_const_mul,(hv v).2,Real.sqrt_div hh.le,Real.rpow_natCast,div_pow,weight,
    ← height_factor d hh hT,Real.rpow_natCast]
  field_simp

end SharpDistanceProfilesRationalPointsSpheres
