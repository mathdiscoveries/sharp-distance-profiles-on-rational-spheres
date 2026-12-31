/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Axial
public import SharpDistanceProfilesRationalPointsSpheres.MovingHit
public import SharpDistanceProfilesRationalPointsSpheres.Packing

/-!
# Counting with disjoint caps

Reflection identifies the cap measures. At scaled radius one quarter,
distinct primitive directions through the cutoff have disjoint closed caps.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1
open Metric
open scoped Pointwise Topology

theorem equal_sphere_caps (v w : Sphere d) (r : ℝ) :
    (sigma d).real {x | dist x.val (v.val) ≤ r} =
      (sigma d).real {x | dist x.val (w.val) ≤ r} := by
  let E (u : Sphere d) := {x : Sphere d | dist x.val (u.val) ≤ r}
  let S (u : Sphere d) := Ioo (0:ℝ) 1 • (Subtype.val '' E u)
  have hm (u) : MeasurableSet (E u) := measurableSet_le
    (continuous_subtype_val.dist continuous_const).measurable measurable_const
  obtain ⟨g,hg⟩ : ∃ g : Space d ≃ₗᵢ[ℝ] Space d, g (v.val) = w.val :=
    ⟨_,Submodule.reflection_sub ((mem_sphere_zero_iff_norm.mp v.property).trans (mem_sphere_zero_iff_norm.mp w.property).symm)⟩
  have he : S v = g ⁻¹' S w := by
    apply Subset.antisymm
    · rintro _ ⟨a,ha,_,⟨x,hx,rfl⟩,rfl⟩
      refine ⟨a,ha,_,⟨⟨g x.val,by simp⟩,?_,rfl⟩,(map_smul g a x.val).symm⟩
      change dist (g x.val) (w.val) ≤ r
      rw [← hg,g.isometry.dist_eq]
      exact hx
    · rintro y ⟨a,ha,_,⟨x,hx,rfl⟩,he⟩
      refine ⟨a,ha,_,⟨⟨g.symm x.val,by simp⟩,?_,rfl⟩,g.injective ?_⟩
      · change dist (g.symm x.val) (v.val) ≤ r
        rw [← g.isometry.dist_eq,g.apply_symm_apply,hg]
        exact hx
      · rw [map_smul,g.apply_symm_apply]
        exact he
  have hp : 0 < volume.real (ball (0 : Space d) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  apply mul_right_cancel₀ hp.ne'
  rw [sector_probability _ (hm v),sector_probability _ (hm w)]
  change (volume (S v)).toReal = (volume (S w)).toReal
  rw [he,← (show MeasurableEmbedding g from
    g.toHomeomorph.toMeasurableEquiv.measurableEmbedding).map_apply,g.measurePreserving.map_eq]

theorem equal_caps (v w : primitive d) (r : ℝ) :
    (sigma d).real {x | dist x.val (direction v) ≤ r} =
      (sigma d).real {x | dist x.val (direction w) ≤ r} := by
  exact equal_sphere_caps ⟨_,direction_sphere v⟩ ⟨_,direction_sphere w⟩ r

theorem small_caps_count (u : primitive d) {T t : ℝ} (hT : 0 < T) (ht : 0 ≤ t)
    (h : ∃ w, inWindow A 0 T w) :
    let c := (sigma d).real {x | dist x.val (direction u) ≤ t/T}
    let m := ({v | allowed A v ∧ height v ≤ T}.ncard : ℝ) * c
    1 - tail A 0 T t ≤ m ∧ (t ≤ 1/4 → 1 - tail A 0 T t = m) := by
  intro c m
  let := sigma_probability d
  let E (v : primitive d) := {x : Sphere d | dist x.val (direction v) ≤ t/T}
  let S := {v | allowed A v ∧ height v ≤ T}
  have hf : S.Finite := (finite_section T).subset fun _ h => h.2
  have he : 1 - tail A 0 T t = (sigma d).real (⋃ v ∈ hf.toFinset, E v) := by
    let D := {x | ENNReal.ofReal t < ENNReal.ofReal T * nearest A 0 T x}
    have hm : MeasurableSet D := measurableSet_lt measurable_const
      (measurable_const.mul (nearest_continuous _ _ _).measurable)
    have hd : Dᶜ = ⋃ v ∈ hf.toFinset, E v := by
      ext x
      simp only [D,mem_compl_iff,mem_ofPred_eq,not_lt,nearest_test hT ht h,mem_iUnion,
        Set.Finite.mem_toFinset,E,S,inWindow,le_div_iff₀ hT]
      exact exists_congr fun v => by
        rw [and_iff_right (ht_pos v).le,mul_comm T,exists_prop]
    rw [← hd,measureReal_compl hm,probReal_univ]
    rfl
  have hs : m = ∑ v ∈ hf.toFinset, (sigma d).real (E v) := by
    change (S.ncard : ℝ) * c = _
    rw [Set.ncard_eq_toFinset_card _ hf,← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl fun v _ => equal_caps u v _
  rw [he,hs]
  refine ⟨measureReal_biUnion_finset_le _ _,fun hsmall => ?_⟩
  apply measureReal_biUnion_finset
  · intro v hv w hw hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hh := direction_spacing (hf.mem_toFinset.mp hv).2 (hf.mem_toFinset.mp hw).2 hne
    have h₁ := (le_div_iff₀ hT).mp (show dist x.val (direction v) ≤ _ from hx)
    have h₂ := (le_div_iff₀ hT).mp (show dist x.val (direction w) ≤ _ from hy)
    have h₃ := mul_le_mul_of_nonneg_left
      (dist_triangle_left (direction v) (direction w) x.val) hT.le
    linarith
  · exact fun _ _ => measurableSet_le
      (continuous_subtype_val.dist continuous_const).measurable measurable_const
  · exact fun _ _ => measure_ne_top _ _

end SharpDistanceProfilesRationalPointsSpheres
