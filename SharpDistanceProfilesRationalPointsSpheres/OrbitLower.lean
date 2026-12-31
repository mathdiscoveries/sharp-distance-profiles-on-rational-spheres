/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.OrbitCaps

/-!
# Lower growth in each congruence orbit

A fixed positive fraction of the sphere is covered by caps of radius
proportional to the reciprocal height cutoff. This gives strict
positivity of every limiting density whenever the limit exists.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1
open scoped Topology

theorem orbit_lower (hd : 1 ≤ d) (hN : 1 ≤ N) (u : primitive d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T in (atTop : Filter ℝ), c ≤ scaledCount (orbit N u) T := by
  let := sigma_probability d
  obtain ⟨D,hD,h⟩ := orbit_caps hd hN u
  refine ⟨(1/2)/(2^(d+1)*D^d),by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with T ht hT
  have hf : {v ∈ orbit N u | height v ≤ T}.Finite :=
    (finite_section T).subset (fun _ hv => hv.2)
  let U := fun v : primitive d => {x : Sphere d | dist x.val (direction v) < D/T}
  have hs : {x : Sphere d | ∃ v ∈ orbit N u, height v ≤ T ∧
      dist x.val (direction v) < D/T} ⊆ ⋃ v ∈ hf.toFinset, U v := by
    rintro x ⟨v,hv,hh,hr⟩
    exact mem_iUnion₂.mpr ⟨v,hf.mem_toFinset.mpr ⟨hv,hh⟩,hr⟩
  rw [div_le_iff₀ (by positivity)]
  refine (((ht.trans (measureReal_mono hs (measure_ne_top _ _))).trans
    (measureReal_biUnion_finset_le hf.toFinset U)).trans
    (Finset.sum_le_sum (fun v _ => sigma_cap (direction v)
      (show 0 < D/T by positivity)))).trans ?_
  unfold scaledCount
  rw [Finset.sum_const,nsmul_eq_mul,div_pow,Set.ncard_eq_toFinset_card _ hf]
  exact le_of_eq (by ring)

theorem orbit_density_pos (hd : 1 ≤ d) (hN : 1 ≤ N)
    {i : Set (primitive d)} (hi : i ∈ range (orbit (d := d) N))
    (hc : Tendsto (scaledCount i) atTop (𝓝 (density i))) : 0 < density i := by
  obtain ⟨u,rfl⟩ := hi
  obtain ⟨c,hc',h⟩ := orbit_lower hd hN u
  exact hc'.trans_le (ge_of_tendsto hc h)

end SharpDistanceProfilesRationalPointsSpheres
