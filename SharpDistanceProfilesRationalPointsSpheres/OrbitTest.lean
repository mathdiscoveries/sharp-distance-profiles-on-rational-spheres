/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Quadrature
public import SharpDistanceProfilesRationalPointsSpheres.TailBounds

/-!
# Test functions for one orbit

The allowance flag can only change from false to true as the rescaled
height increases. Thus the radial volume divided by the height power is
a decreasing test even across the moving lower cutoff.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology

theorem orbit_test (hd : 1 ≤ d) {i : Set (primitive d)}
    (hc : Tendsto (scaledCount i) atTop (𝓝 (density i))) {R : ℝ} (hR : 0 ≤ R)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X in (atTop : Filter ℝ), ∀ T : ℝ, X*R^2 ≤ T →
      ∀ (β : ℝ) (lam : ℝ≥0∞) (w : primitive d), Ici R ⊆ radial (spectrum A w) β →
      |(∑ v ∈ ((finite_section (d := d) T).toFinset.filter (· ∈ i)),
        let s := Real.sqrt (height v / X)
        radialVolume d (spectrum A w) β (allowed A w ∧ lam ≤ ENNReal.ofReal (s^2)) s / s^d) /
        X^d - density i * (2*d * ∫ s in Ici (0:ℝ), kernelTerm A β lam w s)| < ε := by
  let B := d * kappa d * ∫ r in Icc (0:ℝ) R, r ^ (d-1)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (kappa_pos d).le)
    (setIntegral_nonneg measurableSet_Icc fun _ h => pow_nonneg h.1 _)
  filter_upwards [height_quadrature hd hc hR hB he] with X hx
  intro T hT β lam w hr
  let e := fun s : ℝ => allowed A w ∧ lam ≤ ENNReal.ofReal (s^2)
  let V := fun s => radialVolume d (spectrum A w) β (e s) s
  let f := fun s => V s / s^d
  have hn (s : ℝ) : 0 ≤ V s := by
    unfold V radialVolume
    refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (kappa_pos d).le) ?_
    exact setIntegral_nonneg (measurableSet_Ici.inter
      (measurableSet_lt measurable_const (profile_continuous _ _ _).measurable))
      (fun _ h => pow_nonneg h.1 _)
  have hm : AntitoneOn f (Ioi 0) := by
    intro s hs t _ hst
    have hp : 0 < s := hs
    refine div_le_div₀ (hn s) ?_ (pow_pos hp d) (pow_le_pow_left₀ hp.le hst d)
    exact volume_antitone d hr (e := e s) (f := e t) (fun h => ⟨h.1,h.2.trans (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ hp.le hst _))⟩) hp.le hst
  have h : (fun s => s^(2*d-1) * f s) =ᵐ[volume.restrict (Ioi 0)] kernelTerm A β lam w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    change s^(2*d-1) * (V s / s^d) = s^(d-1) * V s
    rw [show 2*d-1 = d-1+d by omega,pow_add]
    field_simp
  rw [integral_Ici_eq_integral_Ioi,← integral_congr_ae h]
  apply hx T hT f hm (fun s hs => div_nonneg (hn _) (pow_nonneg hs.le _))
  · exact fun _ hs => div_le_div_of_nonneg_right (volume_cap hr _ hs.le) (pow_nonneg hs.le _)
  · intro s hs
    unfold f V
    rw [radialVolume_vanish hr hR _ hs,zero_div]
  exact ((kernel_integrable w lam hr hR).mono_set Ioi_subset_Ici_self).congr h.symm

end SharpDistanceProfilesRationalPointsSpheres
