/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.FrozenError
public import SharpDistanceProfilesRationalPointsSpheres.LogWeights
public import SharpDistanceProfilesRationalPointsSpheres.DilationIntegral

/-!
# The constant in the critical moment

Integrate the difference of the true tail and the finite profile sum
with limiting flags. Pointwise convergence and the extra inverse power
in the error bound give a finite limit of the difference of integrals.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology

theorem critical_remainder (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {α : ℝ} (hα : α ∈ Ico (0:ℝ) 1)
    (hc : ∀ i ∈ range (orbit (d := d) N), Tendsto (scaledCount i) atTop (𝓝 (density i)))
    (he : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in (atTop : Filter ℝ),
      ∀ L ∈ Icc 0 (α*T), ∀ t : ℝ, 1 ≤ t →
        |tail A L T t - tailSum A L T t| ≤ C / t ^ (d+1))
    {g : ℝ → ℝ} (hl : ∀ t : ℝ, 0 ≤ t → Tendsto (fun T => tail A (α*T) T t) atTop
      (𝓝 (g t))) :
    ∃ C : ℝ, Tendsto (fun T => moment A α d T -
      ∑ v ∈ (finite_section (d := d) T).toFinset, weight A α d v) atTop (𝓝 C) := by
  obtain ⟨B,hb⟩ := frozen_error hd hN ha hα hc he
  let F := fun T u : ℝ => tail A (α*T) T (u ^ (d:ℝ)⁻¹) -
    frozenSum A α T (u ^ (d:ℝ)⁻¹)
  let f := fun u : ℝ => limUnder atTop (fun T => F T u)
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hi : ∀ᶠ T in (atTop : Filter ℝ), IntegrableOn (F T) (Ioi 0) ∧
      (∫ u in Ioi (0:ℝ), F T u) = moment A α d T -
        ∑ v ∈ (finite_section (d := d) T).toFinset, weight A α d v := by
    filter_upwards [window_moments hd hN ha hα,eventually_gt_atTop 0] with T h₁ hT
    have hu := dilation_integral hp hT zero_lt_one h₁.1 (h₁.2.2 d hp)
    simp only [one_mul,Real.one_rpow,inv_one] at hu
    have hv := frozen_integral hd hN ha hα hT
    refine ⟨hu.1.sub hv.1,?_⟩
    unfold F
    rw [integral_sub hu.1 hv.1,hu.2,hv.2]
  refine ⟨∫ u in Ioi (0:ℝ), f u,Tendsto.congr' (f₁ := fun T => ∫ u in Ioi (0:ℝ), F T u)
    (hi.mono fun _ h => h.2) ?_⟩
  refine tendsto_integral_filter_of_dominated_convergence (F := F) (f := f) _
    (hi.mono fun _ h => h.1.aestronglyMeasurable) ?_
    (power_tail_integrable (d := d+1) (p := d) ⟨hp,by simp⟩ B) ?_
  · filter_upwards [hb] with T h
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs]
    exact h _ (Real.rpow_nonneg (mem_Ioi.mp hu).le _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h0 := Real.rpow_nonneg (mem_Ioi.mp hu).le (d:ℝ)⁻¹
    obtain ⟨c,hc'⟩ := frozen_limit hd hN ha hc hα h0
    have hx : Tendsto (fun T => F T u) atTop (𝓝 (g _ - c)) := (hl _ h0).sub hc'
    unfold f
    rw [hx.limUnder_eq]
    exact hx

end SharpDistanceProfilesRationalPointsSpheres
