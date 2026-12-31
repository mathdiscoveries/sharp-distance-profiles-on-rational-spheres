/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.LayerControl

/-!
# Uniform passage from height sums to integrals

Assume the asymptotic height count on one set of centers. The error is
uniform over decreasing tests with a common cutoff and a power bound.
The tests may be discontinuous, including at a moving window boundary.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology

theorem height_quadrature (hd : 1 ≤ d) {i : Set (primitive d)}
    (hc : Tendsto (scaledCount i) atTop (𝓝 (density i))) {R B : ℝ}
    (hR : 0 ≤ R) (hB : 0 ≤ B) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X in (atTop : Filter ℝ), ∀ T : ℝ, X*R^2 ≤ T → ∀ f : ℝ → ℝ,
      AntitoneOn f (Ioi 0) → (∀ s : ℝ, 0 < s → 0 ≤ f s) →
      (∀ s : ℝ, 0 < s → f s ≤ B / s^d) → (∀ s, R ≤ s → f s = 0) →
      IntegrableOn (fun s => s^(2*d-1) * f s) (Ioi 0) →
      |(∑ v ∈ ((finite_section (d := d) T).toFinset.filter (· ∈ i)),
        f (Real.sqrt (height v / X))) / X^d -
        density i * (2*d * ∫ s in Ioi (0:ℝ), s^(2*d-1) * f s)| < ε := by
  let D := (5^(d+1) + |density i|) * (max (R^d) B)^2
  obtain ⟨δ,hδ,hg⟩ := layer_tolerance (show 0 ≤ D by unfold D; positivity) he
  let η := δ / (2*((R^2)^d + 1))
  have hη : 0 < η := by unfold η; positivity
  have he' : η * (R^2)^d ≤ δ/2 := by
    unfold η
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  obtain ⟨H,hH,hc'⟩ := count_control hc hη
  have ht : Tendsto (fun X : ℝ => H / X^d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega : d ≠ 0))
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (gt_mem_nhds (half_pos hδ))]
    with X hX hh
  intro T hT f hm hn hb hz hi
  let s := ((finite_section (d := d) T).toFinset.filter (· ∈ i))
  let g := fun v : primitive d => f (Real.sqrt (height v / X))
  obtain ⟨hc1,hc2⟩ := continuous_layers hm hn hi
  obtain ⟨hd1,hd2⟩ := discrete_layers s g (fun v => hn _ (Real.sqrt_pos.mpr (div_pos (ht_pos v) hX)))
  rw [← hd2,← hc2,← integral_div,← integral_const_mul,← integral_const_mul,
    ← integral_sub (hd1.div_const _) ((hc1.const_mul _).const_mul _)]
  apply hg _ ((hd1.div_const _).sub ((hc1.const_mul _).const_mul _))
  intro y hy
  obtain ⟨b,hb',hy',hl,hu⟩ := initial_interval hd hR hB hm hb hz hy
  simp only [Pi.sub_apply,s,g]
  rw [section_layer i hX hT hR hy hz,layer_power hd hb'.1 hl hu]
  have hx := layer_discrepancy hd hX hη.le hH hc' hb' hy' hl hu
  refine ⟨hx.1.trans ?_,hx.2⟩
  exact (add_le_add he' (le_of_lt hh)).trans (by linarith)

end SharpDistanceProfilesRationalPointsSpheres
