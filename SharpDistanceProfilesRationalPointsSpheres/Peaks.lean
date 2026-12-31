/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Uniform
public import SharpDistanceProfilesRationalPointsSpheres.Windows
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# Attainment of the model maximum

No positive pairing has radial endpoint below one. This gap provides
a fixed positive lower bound on all peaks. A uniform bound above then
reduces the search for the largest weighted peak to a finite height section.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

theorem profile_half (v : primitive d) {β R : ℝ} (hr : Ici R ⊆ radial (spectrum A v) β)
    (e : Prop) : 1/2 ≤ profile (spectrum A v) β e (1/2) := by
  let S := if e then insert 0 (radial (spectrum A v) β) else radial (spectrum A v) β
  have hS : R ∈ S := by
    unfold S
    split
    · exact mem_insert_of_mem _ (hr self_mem_Ici)
    · exact hr self_mem_Ici
  apply (Metric.le_infDist ⟨R,hS⟩).mpr
  intro x hx
  have hx' : x = 0 ∨ x ∈ radial (spectrum A v) β := by
    change x ∈ S at hx
    unfold S at hx
    split at hx
    · exact hx
    · exact Or.inr hx
  rw [Real.dist_eq]
  rcases hx' with rfl|⟨k,hk,hle,_⟩
  · norm_num
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk.1)
  have hx1 : 1 ≤ x := le_trans (Real.le_sqrt_of_sq_le (by linarith)) hle
  exact le_trans (by linarith : 1/2 ≤ -(1/2-x)) (neg_le_abs _)

/-- The bound on the weighted peaks outside the finite section uses only height. -/
theorem weighted_maximum (w : primitive d) (peak : primitive d → ℝ)
    {R : ℝ} (hp : ∀ v, peak v ∈ Icc (1/2) R) :
    ∃ P : ℝ, IsGreatest (range fun v => peak v / Real.sqrt (height v)) P := by
  let f := fun v => peak v / Real.sqrt (height v)
  have hw := Real.sqrt_pos.mpr (ht_pos w)
  have hpw : 0 < f w := div_pos (lt_of_lt_of_le (by norm_num) (hp w).1) hw
  have hb (v : primitive d) (hv : f w ≤ f v) : height v ≤ (R / f w)^2 := by
    have hm : f w * Real.sqrt (height v) ≤ R :=
      ((le_div_iff₀ (Real.sqrt_pos.mpr (ht_pos v))).mp hv).trans (hp v).2
    rw [mul_comm] at hm
    have hq := (le_div_iff₀ hpw).mpr hm
    exact (Real.sqrt_le_iff.mp hq).2
  obtain ⟨v,_,hm⟩ := Set.exists_max_image _ f (finite_section (d := d) ((R / f w)^2))
    ⟨w,hb w le_rfl⟩
  refine ⟨f v,⟨v,rfl⟩,?_⟩
  rintro _ ⟨u,rfl⟩
  rcases le_total (f w) (f u) with h|h
  · exact hm u (hb u h)
  · exact h.trans (hm w (hb w le_rfl))

/-- Realize a prescribed chord length for the lower covering estimate. -/
theorem chord_exists (hd : 1 ≤ d) (v : primitive d) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) :
    ∃ x : Sphere d, dist x.val (direction v) = r := by
  have hdim : 1 < Module.rank ℝ (Space d) := by
    rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < d+1 by omega)
  have hv := direction_sphere v
  have hn : ‖direction v‖ = 1 := by simpa [Metric.mem_sphere] using hv
  have ha : -direction v ∈ Metric.sphere (0 : Space d) 1 := by simp [hn]
  have he : dist (-direction v) (direction v) = 2 := by
    rw [dist_comm,dist_eq_norm,sub_neg_eq_add,← two_smul ℝ,norm_smul,hn]
    norm_num
  have h := (isPreconnected_sphere hdim 0 1).intermediate_value hv ha
    (f := fun y => dist y (direction v)) (continuous_id.dist continuous_const).continuousOn
  obtain ⟨x,hx,hxr⟩ := h (show r ∈ Icc (dist (direction v) (direction v))
    (dist (-direction v) (direction v)) by rwa [dist_self,he])
  exact ⟨⟨x,hx⟩,hxr⟩

end SharpDistanceProfilesRationalPointsSpheres
