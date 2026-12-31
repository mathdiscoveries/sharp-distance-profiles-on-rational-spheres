/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.PairCount

/-!
# Regrouping by the norm of the scalar

A nonzero total sum ensures summability on the product for every
sufficiently large cutoff.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology
local notation "GZ" => GaussianInt

local notation "NZ" => {a : GZ // a ≠ 0}
theorem chart_count_limit :
    Tendsto (fun T : ℝ => (∑' a : NZ, ∑' v : primitive 2,
      if (chartScale v : ℝ) * height v ≤ T / (a.val.norm : ℝ) then (1:ℝ) else 0) / T^2)
      atTop (𝓝 (Real.pi^2/2)) := by
  obtain ⟨f,hf⟩ := gaussian_pair_equiv
  apply pair_count.congr'
  filter_upwards [pair_count.eventually (lt_mem_nhds (by positivity : (0:ℝ) < Real.pi^2/2))]
    with T hT
  let F (z : {z : GZ × GZ // z ≠ 0}) : ℝ :=
    if (z.val.1.norm : ℝ) + z.val.2.norm ≤ T then 1 else 0
  change 0 < (∑' z, F z) / T^2 at hT
  change (∑' z, F z) / T^2 = _
  rw [← f.tsum_eq]
  have hs : Summable (fun w => F (f w)) := by
    by_contra h
    rw [← f.tsum_eq,tsum_eq_zero_of_not_summable h,zero_div] at hT
    exact lt_irrefl _ hT
  rw [hs.tsum_prod]
  congr 1
  refine tsum_congr fun a => tsum_congr fun v => ?_
  have ha : (0:ℝ) < a.val.norm := Int.cast_pos.mpr (GaussianInt.norm_pos.mpr a.property)
  unfold F
  simp only [hf,le_div_iff₀ ha,mul_assoc,mul_comm (a.val.norm : ℝ)]

end SharpDistanceProfilesRationalPointsSpheres
