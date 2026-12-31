/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.CenteredPrimitive
public import SharpDistanceProfilesRationalPointsSpheres.PartialLog
public import SharpDistanceProfilesRationalPointsSpheres.OrbitCounts

/-! The logarithmically weighted count has a finite constant term on every orbit. -/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology

theorem orbit_logarithm (hd : 1 ≤ d) (hN : 1 ≤ N) (i : Set (primitive d))
    (hi : i ∈ range (orbit (d := d) N)) :
    ∃ c b : ℝ, Tendsto (fun T => logSection i T - d*c*Real.log T) atTop (𝓝 b) := by
  have hc := (orbit_counts hd hN i hi).1
  obtain ⟨v,rfl⟩ := hi
  obtain ⟨c,r,hr⟩ := centered_primitive hd hN v
  refine ⟨c,_,(hc.add ((hr.comp Real.tendsto_log_atTop).const_mul (d:ℝ))).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  have he := section_by_parts (orbit N v) (Real.log_nonneg hT)
  rw [Real.exp_log (zero_lt_one.trans_le hT)] at he
  dsimp only [Function.comp_apply]
  rw [he]
  ring

end SharpDistanceProfilesRationalPointsSpheres
