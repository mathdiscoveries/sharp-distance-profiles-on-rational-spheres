/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.ContinuousLayers
public import SharpDistanceProfilesRationalPointsSpheres.DiscreteLayers
public import SharpDistanceProfilesRationalPointsSpheres.LayerCake

/-!
# Uniform errors on height layers

Integrability of a quadratic majorant turns uniform smallness at every
positive level into smallness of the integrated discrepancy.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology

theorem layer_tolerance {D ε : ℝ} (hD : 0 ≤ D) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ g : ℝ → ℝ, IntegrableOn g (Ioi 0) →
      (∀ y : ℝ, 0 < y → |g y| ≤ δ ∧ |g y| ≤ D/(max 1 y)^2) →
      |∫ y in Ioi (0:ℝ), g y| < ε := by
  let w := fun y : ℝ => D/(max 1 y)^2
  have hi : IntegrableOn w (Ioi 0) := by
    simpa [w] using power_tail_integrable (d := 2) (p := 1) (by norm_num) D
  have hn (y : ℝ) : 0 ≤ w y := by unfold w; positivity
  have hm (δ : ℝ) : Measurable (fun y => min δ (w y)) := by unfold w; fun_prop
  have ht : Tendsto (fun δ : ℝ => ∫ y in Ioi (0:ℝ), min δ (w y)) (𝓝[>] 0) (𝓝 0) := by
    have hz : Tendsto (fun δ : ℝ => ∫ y in Ioi (0:ℝ), min δ (w y)) (𝓝[>] 0)
        (𝓝 (∫ _y in Ioi (0:ℝ), (0:ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence w
        (Eventually.of_forall fun δ => (hm δ).aestronglyMeasurable) ?_ hi ?_
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        filter_upwards with y
        rw [Real.norm_eq_abs,abs_of_nonneg (le_min (le_of_lt hδ) (hn y))]
        exact min_le_right _ _
      filter_upwards with y
      simpa [min_eq_left (hn y)] using
        ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).min (tendsto_const_nhds (x := w y)))
    simpa using hz
  obtain ⟨δ,hδ,h⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and (ht.eventually (gt_mem_nhds he))).exists
  refine ⟨δ,hδ,?_⟩
  intro g hg hb
  have hm' : IntegrableOn (fun y => min δ (w y)) (Ioi 0) := by
    refine hi.mono' (hm δ).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (le_of_lt hδ) (hn y))]
    exact min_le_right _ _
  refine lt_of_le_of_lt (abs_integral_le_integral_abs) (lt_of_le_of_lt
    (integral_mono_ae hg.abs hm' ?_) h)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact le_min (hb y hy).1 (hb y hy).2

theorem layer_discrepancy {i : Set (primitive d)} {R B X y b η H : ℝ}
    (hd : 1 ≤ d) (hX : 0 < X) (hη : 0 ≤ η) (hH : 0 ≤ H)
    (hc : ∀ Y : ℝ, 0 ≤ Y →
      |({v ∈ i | height v ≤ Y}.ncard : ℝ) - density i * Y^d| ≤ η * Y^d + H)
    (hb : b ∈ Icc 0 R) (hy : y*b^d ≤ B)
    {S : Set ℝ} (hl : Ioo 0 b ⊆ S) (hu : S ⊆ Ioc 0 b) :
    let E := |({v ∈ i | Real.sqrt (height v/X) ∈ S}.ncard : ℝ) / X^d -
      density i * (b^2)^d|
    E ≤ η * (R^2)^d + H / X^d ∧
    E ≤ (5^(d+1) + |density i|) * (max (R^d) B)^2 / (max 1 y)^2 := by
  let s := {v ∈ i | Real.sqrt (height v/X) ∈ S}
  have h0 := hb.1
  obtain ⟨h1,h2⟩ := initial_heights (i := i) hX h0 hl hu
  have he : |(s.ncard : ℝ) / X^d - density i * (b^2)^d| =
      |(s.ncard : ℝ) - density i * (X*b^2)^d| / X^d := by
    rw [div_sub' (by positivity),abs_div,abs_of_pos (pow_pos hX _),mul_pow,
      mul_left_comm (X^d)]
  dsimp only
  rw [he]
  constructor
  · apply le_trans (div_le_div_of_nonneg_right
      (endpoint_control hd hH hc (by positivity) s h1 h2) (pow_pos hX d).le)
    rw [add_div,mul_pow,mul_left_comm η, mul_div_cancel_left₀ _ (pow_pos hX _).ne']
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ h0 hb.2 _) _) hη) _
  have hcount := height_count s (show 0 ≤ X*b^2 by positivity) (fun _ hv => (h2 hv).2)
  have hbound : |(s.ncard : ℝ) - density i * (X*b^2)^d| ≤
      (5^(d+1) + |density i|) * (X*b^2)^d := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _),abs_mul,
      abs_of_nonneg (show 0 ≤ (X*b^2)^d by positivity),add_mul]
    exact add_le_add_left hcount _
  have hm : max 1 y * b^d ≤ max (R^d) B := by
    rw [max_mul_of_nonneg _ _ (by positivity),one_mul]
    exact max_le_max (pow_le_pow_left₀ h0 hb.2 _) hy
  apply le_trans (div_le_div_of_nonneg_right hbound (pow_pos hX d).le)
  rw [mul_pow,mul_left_comm _ (X^d),mul_div_cancel_left₀ _ (pow_pos hX _).ne',
    mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀ (by positivity),← pow_mul,mul_comm 2 d,pow_mul,← mul_pow,mul_comm]
  exact pow_le_pow_left₀ (by positivity) hm _

end SharpDistanceProfilesRationalPointsSpheres
