/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.OrbitProduct
public import SharpDistanceProfilesRationalPointsSpheres.CapSqueeze
public import SharpDistanceProfilesRationalPointsSpheres.CapLower
public import SharpDistanceProfilesRationalPointsSpheres.OrbitLower
public import SharpDistanceProfilesRationalPointsSpheres.InvariantProbability

/-!
# Ordinary height counts on congruence orbits

Divide the limiting hit probability by the limiting scaled cap area.
The lower bounds for area and orbit counts give strict positivity.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology

theorem scaled_area (hd : 1 ≤ d) (u : primitive d) :
    ∃ b : ℝ, 0 < b ∧ Tendsto (fun T : ℝ => T^d *
      (sigma d).real {x | dist x.val (direction u) ≤ (1/4)/T}) atTop (𝓝 b) := by
  let V := radialVolume d {2} 0 False (7/4)
  obtain ⟨C,hC⟩ := cap_squeeze hd u
  have h (c : ℝ) : Tendsto (fun T : ℝ => c/T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hl := (((h 2).pow 2).const_sub 1 |>.pow (d+1)).mul (((h 4).const_mul C).const_sub V)
  have hu := ((h 5).const_mul C).const_add V
  norm_num only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sub_zero,
    one_pow,one_mul,add_zero] at hl hu
  have hv := tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (hC.mono fun _ h' => h'.1) (hC.mono fun _ h' => h'.2)
  obtain ⟨b,hb,hb'⟩ := cap_area_lower hd u
  exact ⟨V,hb.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds hv hb'),hv⟩

theorem orbit_counts (hd : 1 ≤ d) (hN : 1 ≤ N) (i : Set (primitive d))
    (hi : i ∈ range (orbit (d := d) N)) :
    Tendsto (scaledCount i) atTop (𝓝 (density i)) ∧ 0 < density i := by
  obtain ⟨v,rfl⟩ := hi
  obtain ⟨μ,hμ,hinv⟩ := invariant_probability d N hd hN
  obtain ⟨c,hc⟩ := orbit_product hd μ hinv v
  obtain ⟨b,hb,hb'⟩ := scaled_area hd v
  have h : Tendsto (scaledCount (orbit N v)) atTop (𝓝 (c/b)) := by
    apply (hc.div hb' hb.ne').congr'
    filter_upwards [hb'.eventually (lt_mem_nhds hb)] with T hT
    exact mul_div_cancel_right₀ _ (ne_of_gt hT)
  have h' : Tendsto (scaledCount (orbit N v)) atTop (𝓝 (density (orbit N v))) := by
    rw [density,h.limUnder_eq]
    exact h
  exact ⟨h',orbit_density_pos hd hN (mem_range_self _) h'⟩

end SharpDistanceProfilesRationalPointsSpheres
