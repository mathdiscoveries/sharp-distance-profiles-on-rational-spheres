/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.FrozenOrbits

/-!
# Error against profiles with fixed flags

The profile expansion applies above a fixed cutoff. Below that cutoff
the level-zero profile sum bounds all profile sums by monotonicity.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology

theorem frozen_error (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {α : ℝ} (hα : α ∈ Ico (0:ℝ) 1)
    (hc : ∀ i ∈ range (orbit (d := d) N), Tendsto (scaledCount i) atTop (𝓝 (density i)))
    (he : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in (atTop : Filter ℝ),
      ∀ L ∈ Icc 0 (α*T), ∀ t : ℝ, 1 ≤ t →
        |tail A L T t - tailSum A L T t| ≤ C / t ^ (d+1)) :
    ∃ B : ℝ, ∀ᶠ T in (atTop : Filter ℝ), ∀ t : ℝ, 0 ≤ t →
      |tail A (α*T) T t - frozenSum A α T t| ≤ B / (max 1 t)^(d+1) := by
  obtain ⟨C,hC,h⟩ := he
  obtain ⟨M,hM,hm⟩ := frozen_high hd hN ha hα
  obtain ⟨b,hb⟩ := frozen_limit hd hN ha hc hα (le_refl 0)
  refine ⟨max C ((2+|b|) * M^(d+1)),?_⟩
  filter_upwards [h,hb.eventually (gt_mem_nhds (show b < |b|+1 by linarith [le_abs_self b])),
    eventually_gt_atTop 0] with T h₁ h₂ hT
  intro t ht
  by_cases hu : M ≤ t
  · rw [max_eq_right (hM.trans hu),hm T hT t hu]
    exact (h₁ _ ⟨mul_nonneg hα.1 hT.le,le_rfl⟩ t (hM.trans hu)).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  let _ := sigma_probability d
  have ht₁ : tail A (α*T) T t ≤ 1 := measureReal_le_one
  have ht₂ : 0 ≤ tail A (α*T) T t := measureReal_nonneg
  obtain ⟨hs,hs'⟩ := frozen_bounds hd hN ha hα hT ht
  have hx : |tail A (α*T) T t - frozenSum A α T t| ≤ 2+|b| := by
    rw [abs_le]
    constructor <;> linarith [abs_nonneg b]
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul hx (pow_le_pow_left₀ (by positivity) (max_le hM (le_of_not_ge hu)) _)
    (by positivity) (by positivity)).trans (le_max_right _ _)

end SharpDistanceProfilesRationalPointsSpheres
