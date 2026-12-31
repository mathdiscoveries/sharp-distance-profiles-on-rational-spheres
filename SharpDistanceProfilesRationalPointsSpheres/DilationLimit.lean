/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.DilationError
public import SharpDistanceProfilesRationalPointsSpheres.DilationIntegral

/-!
# A finite difference of the moments

For positive orders below d+1 the cancellation estimate supplies an
integrable majorant. Convergence of the strict tails then gives a
limit for the difference at heights T and 4T.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology

theorem dilation_limit (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {α p : ℝ} (hα : α ∈ Ico (0:ℝ) 1) (hp : 0 < p) (hp' : p < (d:ℝ)+1)
    (he : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in (atTop : Filter ℝ),
      ∀ L ∈ Icc 0 (α*T), ∀ t : ℝ, 1 ≤ t →
        |tail A L T t - tailSum A L T t| ≤ C / t ^ (d+1))
    {g : ℝ → ℝ} (hl : ∀ t : ℝ, 0 ≤ t → Tendsto (fun T => tail A (α*T) T t) atTop
      (𝓝 (g t))) :
    ∃ C : ℝ, Tendsto (fun T => moment A α p T -
      (2^d/(2:ℝ)^p)*moment A α p (4*T)) atTop (𝓝 C) := by
  obtain ⟨B,hb⟩ := dilation_error hd hN ha hα he
  let F := fun T u : ℝ => tail A (α*T) T (u ^ p⁻¹) -
    2^d * tail A (α*(4*T)) (4*T) (2*u ^ p⁻¹)
  let f := fun u : ℝ => g (u ^ p⁻¹) - 2^d * g (2*u ^ p⁻¹)
  have hw := window_moments hd hN ha hα
  have hi : ∀ᶠ T in (atTop : Filter ℝ), IntegrableOn (F T) (Ioi 0) ∧
      (∫ u in Ioi (0:ℝ), F T u) =
        moment A α p T - (2^d/(2:ℝ)^p)*moment A α p (4*T) := by
    filter_upwards [hw,four_atTop.eventually hw,eventually_gt_atTop 0] with T h₁ h₂ hT
    have hu := dilation_integral hp hT zero_lt_one h₁.1 (h₁.2.2 p hp)
    simp only [one_mul,Real.one_rpow,inv_one] at hu
    have hv := dilation_integral hp (by positivity : 0 < 4*T) (by norm_num : (0:ℝ) < 2)
      h₂.1 (h₂.2.2 p hp)
    refine ⟨hu.1.sub (hv.1.const_mul _),?_⟩
    unfold F
    rw [integral_sub hu.1 (hv.1.const_mul _),integral_const_mul,hu.2,hv.2,div_eq_mul_inv,
      mul_assoc]
  refine ⟨∫ u in Ioi (0:ℝ), f u,Tendsto.congr' (f₁ := fun T => ∫ u in Ioi (0:ℝ), F T u)
    (hi.mono fun _ h => h.2) ?_⟩
  refine tendsto_integral_filter_of_dominated_convergence (F := F) (f := f) _
    (hi.mono fun _ h => h.1.aestronglyMeasurable) ?_
    (power_tail_integrable (d := d+1) (p := p) ⟨hp,by simpa using hp'⟩ B) ?_
  · filter_upwards [hb] with T h
    exact Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact h _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h0 := Real.rpow_nonneg (mem_Ioi.mp hu).le p⁻¹
    exact (hl _ h0).sub (((hl (2*u ^ p⁻¹) (by positivity)).comp four_atTop).const_mul _)

end SharpDistanceProfilesRationalPointsSpheres
