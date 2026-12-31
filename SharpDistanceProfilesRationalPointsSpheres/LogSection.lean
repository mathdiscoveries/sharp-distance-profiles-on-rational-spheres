/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Distribution

/-!
# Recovering a count from logarithmic weights

Each center through height T contributes its weight on the interval
from zero to the d-th power of its relative height. The product of
weight and interval length is independent of the center.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


/-- Sum of inverse d-th powers of heights in a closed section of a set of centers. -/
def logSection (i : Set (primitive d)) (T : ℝ) :=
  ∑ v ∈ ((finite_section T).toFinset.filter (· ∈ i)), ((height v)^d)⁻¹

theorem logSection_mono (i : Set (primitive d)) : Monotone (logSection i) := by
  intro x y hxy
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · simp only [Finset.subset_iff, Finset.mem_filter,Finite.mem_toFinset,mem_ofPred_eq]
    exact fun _ h => ⟨h.1.trans hxy,h.2⟩
  intro v _ _
  have := ht_pos v
  positivity

theorem logSection_small (i : Set (primitive d)) {X : ℝ} (hX : X < 1) :
    logSection i X = 0 := by
  refine Finset.sum_eq_zero fun v hv => ?_
  have hx : height v ≤ X := (finite_section X).mem_toFinset.mp (Finset.mem_filter.mp hv).1
  exact (hX.not_ge ((ht_one v).trans hx)).elim

theorem count_integral (hd : 1 ≤ d) (i : Set (primitive d)) {T : ℝ} (hT : 0 < T) :
    (∫ u in Ioc (0:ℝ) 1, logSection i T - logSection i (T * u ^ (d:ℝ)⁻¹)) =
      scaledCount i T := by
  let s := (finite_section T).toFinset.filter (· ∈ i)
  let z := fun v : primitive d => (height v/T)^d
  let F := fun v u => (Iio (z v)).indicator (fun _ => ((height v)^d)⁻¹) u
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have he : (fun u => logSection i T - logSection i (T * u ^ (d:ℝ)⁻¹)) =ᵐ[
      volume.restrict (Ioc (0:ℝ) 1)] (fun u => ∑ v ∈ s, F v u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have h := Real.rpow_le_one hu.1.le hu.2 (inv_nonneg.2 hp.le)
    have hh : T * u ^ (d:ℝ)⁻¹ ≤ T := mul_le_of_le_one_right hT.le h
    rw [mul_comm T] at hh
    have hsub : ((finite_section (T * u ^ (d:ℝ)⁻¹)).toFinset.filter (· ∈ i)) =
        s.filter (fun v => ¬ u < z v) := by
      ext v
      have hv := ht_pos v
      simp only [s,z,Finset.mem_filter,Finite.mem_toFinset,mem_ofPred_eq,not_lt,
        ← Real.rpow_natCast,← Real.le_rpow_inv_iff_of_pos (div_pos hv hT).le hu.1.le hp,
        div_le_iff₀ hT,mul_comm T]
      constructor
      · exact fun h => ⟨⟨h.1.trans hh,h.2⟩,h.1⟩
      exact fun h => ⟨h.2,h.1.2⟩
    unfold logSection
    change ∑ v ∈ s, ((height v)^d)⁻¹ - _ = _
    rw [hsub,← Finset.sum_filter_add_sum_filter_not s (fun v => u < z v),add_sub_cancel_right,
      Finset.sum_filter]
    simp only [F,Set.indicator,mem_Iio]
  have hi (v : primitive d) : IntegrableOn (F v) (Ioc 0 1) :=
    (integrableOn_const (by simp : volume (Ioc (0:ℝ) 1) ≠ ∞)).indicator measurableSet_Iio
  rw [integral_congr_ae he,integral_finsetSum _ fun v _ => hi v]
  have hcard : s.card = {v ∈ i | height v ≤ T}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp [s,and_comm]
  unfold scaledCount
  rw [← hcard,← mul_one (s.card:ℝ),mul_div_assoc,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hx : height v ≤ T := (finite_section T).mem_toFinset.mp (Finset.mem_filter.mp hv).1
  have h0 := ht_pos v
  have hz : z v ≤ 1 := pow_le_one₀ (div_pos h0 hT).le ((div_le_one hT).2 hx)
  have H : Ioc (0:ℝ) 1 ∩ Iio (z v) = Ioo 0 (z v) := by
    ext u
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le.trans hz⟩,h.2⟩⟩
  unfold F
  rw [setIntegral_indicator measurableSet_Iio,H,setIntegral_const,Real.volume_real_Ioo_of_le
    (show 0 ≤ z v by unfold z; positivity),sub_zero,smul_eq_mul]
  unfold z
  rw [div_pow]
  field_simp

end SharpDistanceProfilesRationalPointsSpheres
