/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.CapBound
public import SharpDistanceProfilesRationalPointsSpheres.WeightedSections

/-!
# Summing cap bounds

Use the weighted section estimate at the height cutoff dictated by
the scaled tail level.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

theorem union_caps (hd : 1 ≤ d) {Y R T : ℝ} (hY : 0 ≤ Y) (hR : 0 < R) (hT : 0 < T)
    (E : Set (Sphere d))
    (h : ∀ x ∈ E, ∃ v : primitive d, Real.sqrt (height v) ≤ Y ∧
      dist x.val (direction v) < R / Real.sqrt (height v*T)) :
    (sigma d).real E ≤ 2 * (5^(d+1) * 2^d) * Y^d * (2^(d+1)*(R/Real.sqrt T)^d) := by
  let := sigma_probability d
  let s := (finite_section (d := d) (Y^2)).toFinset
  let U := fun v : primitive d => {x : Sphere d | dist x.val (direction v) <
    R / Real.sqrt (height v*T)}
  have hs (v : primitive d) : v ∈ s ↔ Real.sqrt (height v) ≤ Y := by
    simp [s,Real.sqrt_le_iff,hY]
  have he : E ⊆ ⋃ v ∈ s, U v := by
    intro x hx
    obtain ⟨v,hv,hu⟩ := h x hx
    exact mem_iUnion₂.mpr ⟨v,(hs v).mpr hv,hu⟩
  refine (measureReal_mono he (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le s U).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (weighted_section hd s hY (fun v hv => (hs v).mp hv)) (by positivity))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro v _
  have hv := ht_pos v
  apply (sigma_cap (direction v) (show 0 < R / Real.sqrt (height v*T) by positivity)).trans
  rw [Real.sqrt_mul hv.le,div_pow,mul_pow,div_pow]
  exact le_of_eq (by ring)

end SharpDistanceProfilesRationalPointsSpheres
