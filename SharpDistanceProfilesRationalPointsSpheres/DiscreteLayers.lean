/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.InitialIntervals

/-!
# Summing layers of a finite height section

For a nonnegative function on the centers, the count of section points
strictly above each level integrates over positive levels to the sum of
its values on the section. The count agrees with that on the whole orbit once
the section includes the support.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


theorem discrete_layers (s : Finset (primitive d)) (g : primitive d → ℝ)
    (hn : ∀ v, 0 ≤ g v) :
    IntegrableOn (fun y => ((s.filter fun v => y < g v).card : ℝ)) (Ioi 0) ∧
    (∫ y in Ioi (0:ℝ), ((s.filter fun v => y < g v).card : ℝ)) = ∑ v ∈ s, g v := by
  let F := fun v y => (Iio (g v)).indicator (fun _ => (1:ℝ)) y
  have he : (fun y => ((s.filter fun v => y < g v).card : ℝ)) =
      fun y => ∑ v ∈ s, F v y := by
    funext y
    simp [F,Set.indicator]
  have hi (v : primitive d) : IntegrableOn (F v) (Ioi 0) := by
    unfold F
    rw [IntegrableOn,integrable_indicator_iff measurableSet_Iio,IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio,Iio_inter_Ioi]
    exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  rw [he]
  refine ⟨integrable_finsetSum _ fun v _ => hi v,?_⟩
  rw [integral_finsetSum _ fun v _ => hi v]
  apply Finset.sum_congr rfl
  intro v _
  unfold F
  rw [setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,setIntegral_const,
    Real.volume_real_Ioo_of_le (hn v),sub_zero,smul_eq_mul,mul_one]

theorem section_layer (i : Set (primitive d)) {X T R y : ℝ} (hX : 0 < X)
    (hT : X*R^2 ≤ T) (hR : 0 ≤ R) (hy : 0 < y) {f : ℝ → ℝ}
    (hz : ∀ s, R ≤ s → f s = 0) :
    ((((finite_section (d := d) T).toFinset.filter (· ∈ i)).filter
      fun v => y < f (Real.sqrt (height v/X))).card) =
      {v ∈ i | Real.sqrt (height v/X) ∈ {s | 0 < s ∧ y < f s}}.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  have hp := div_pos (ht_pos v) hX
  simp only [Finset.mem_coe,Finset.mem_filter,Finite.mem_toFinset,mem_ofPred_eq,
    Real.sqrt_pos.mpr hp,true_and]
  refine ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨?_,h.1⟩,h.2⟩⟩
  refine le_trans ?_ hT
  rw [mul_comm,← div_le_iff₀ hX,← Real.sqrt_le_left hR]
  exact le_of_not_ge fun hn => h.2.not_ge ((hz _ hn).le.trans hy.le)

end SharpDistanceProfilesRationalPointsSpheres
