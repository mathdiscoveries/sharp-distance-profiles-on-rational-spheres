/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.WeightedSections
public import SharpDistanceProfilesRationalPointsSpheres.Weights

/-!
# Bounds for the profile sum

Under orbit finiteness the common radial support bounds the height cutoff
for every positive tail level. The truncated height estimate then controls
the entire finite sum.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


theorem volume_cap {B : Set ℕ} {R β s : ℝ} (hr : Ici R ⊆ radial B β)
    (e : Prop) (hs : 0 ≤ s) :
    radialVolume d B β e s ≤
      d * kappa d * ∫ r in Icc (0:ℝ) R, r ^ (d-1) := by
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (kappa_pos d).le)
  apply setIntegral_mono_set ((continuous_id.pow (d-1)).integrableOn_Icc)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact pow_nonneg hx.1 _
  refine Eventually.of_forall fun r h => ⟨h.1, le_of_not_gt fun hg => ?_⟩
  exact h.2.not_ge ((profile_zero e (hr hg.le)).le.trans hs)

theorem radialVolume_vanish {B : Set ℕ} {R β s : ℝ} (hr : Ici R ⊆ radial B β)
    (hR : 0 ≤ R) (e : Prop) (hs : R ≤ s) :
    radialVolume d B β e s = 0 := by
  have h : {r | 0 ≤ r ∧ s < profile B β e r} = ∅ :=
    eq_empty_of_forall_notMem fun r h => (h.2.not_ge ((profile_bound hr hR e h.1).trans hs))
  simp [radialVolume,h]

theorem root_factor (v : primitive d) {T : ℝ} (hT : 0 < T) :
    (height v * T) ^ (-(d:ℝ) / 2) =
      ((Real.sqrt (height v))^d)⁻¹ * ((Real.sqrt T)^d)⁻¹ := by
  have hv := ht_pos v
  rw [neg_div,Real.rpow_neg (by positivity), show (d:ℝ)/2 = 1/2 * d by ring,
    Real.rpow_mul_natCast (by positivity), ← Real.sqrt_eq_rpow,Real.sqrt_mul hv.le,mul_pow,
    mul_inv]

/-- Apply the height bound only on the support of the sum. -/
theorem supported_sum (hd : 1 ≤ d) (s : Finset (primitive d)) (f : primitive d → ℝ)
    {Y C : ℝ} (hy : 0 ≤ Y) (hc : 0 ≤ C)
    (hb : ∀ v, f v ≤ ((Real.sqrt (height v))^d)⁻¹ * C)
    (hz : ∀ v ∈ s, Y < Real.sqrt (height v) → f v = 0) :
    ∑ v ∈ s, f v ≤ 2 * (5^(d+1) * 2^d) * Y^d * C := by
  let u := s.filter fun v => Real.sqrt (height v) ≤ Y
  have he : ∑ v ∈ u, f v = ∑ v ∈ s, f v := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro v hv hn
    exact hz v hv (lt_of_not_ge fun h => hn (Finset.mem_filter.mpr ⟨hv,h⟩))
  rw [← he]
  apply le_trans (Finset.sum_le_sum (s := u) (fun v _ => hb v))
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (weighted_section hd u hy fun _ h => (Finset.mem_filter.mp h).2) hc

theorem tail_as_sum (A : Set (Fin (d+2) → ZMod N)) (L T t : ℝ) :
    tailSum A L T t = ∑ v ∈ (finite_section (d := d) T).toFinset,
      (height v * T) ^ (-(d:ℝ)/2) * radialVolume d (spectrum A v) (L/T)
        (inWindow A L T v) (t * Real.sqrt (height v / T)) := by
  let _ : Fintype {v : primitive d // height v ≤ T} := (finite_section T).fintype
  unfold tailSum
  rw [tsum_fintype]
  apply Finset.sum_bij (fun v _ => v.val)
  · exact fun v _ => (finite_section (d := d) T).mem_toFinset |>.mpr v.property
  · exact fun _ _ _ _ h => Subtype.ext h
  · exact fun v hv => ⟨⟨v,((finite_section (d := d) T).mem_toFinset).mp hv⟩, Finset.mem_univ _, rfl⟩
  · exact fun _ _ => rfl

theorem tail_sum_bound (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    (hf : (range (orbit (d := d) N)).Finite) {ρ : ℝ} (hρ : ρ ∈ Ico (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 < T → ∀ L ∈ Icc 0 (ρ*T), ∀ t : ℝ, 0 ≤ t →
      tailSum A L T t ≤ C / (max 1 t)^d := by
  obtain ⟨R,hR,hr⟩ := uniform_ray hd hN ha hf hρ
  let U := max 1 R
  have hU : 1 ≤ U := le_max_left _ _
  have hu : 0 < U := lt_of_lt_of_le zero_lt_one hU
  let V := max 1 ((d:ℝ) * kappa d * ∫ r in Icc (0:ℝ) R, r ^ (d-1))
  have hv : 0 < V := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨2 * (5^(d+1)*2^d) * U^d * V,by positivity,?_⟩
  intro T hT L hL t ht
  have hβ : L/T ∈ Icc 0 ρ := ⟨div_nonneg hL.1 hT.le,(div_le_iff₀ hT).mpr hL.2⟩
  have ht' : 0 < max 1 t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [tail_as_sum]
  apply le_trans (supported_sum hd _ _ (Y := U * Real.sqrt T / max 1 t)
    (C := ((Real.sqrt T)^d)⁻¹ * V) (by positivity) (by positivity) ?_ ?_)
  · rw [div_pow,mul_pow]
    have h := Real.sqrt_pos.mpr hT
    field_simp
    exact le_rfl
  · intro v
    rw [root_factor v hT,mul_assoc]
    have h := ht_pos v
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (volume_cap (hr v _ hβ) _ (by positivity)).trans (le_max_right _ _)
  · intro v hmem hgt
    have hh : height v ≤ T := ((finite_section (d := d) T).mem_toFinset).mp hmem
    have hmax : 1 < t := by
      by_contra! hle
      rw [max_eq_left hle, div_one] at hgt
      exact hgt.not_ge ((Real.sqrt_le_sqrt hh).trans (le_mul_of_one_le_left
        (Real.sqrt_nonneg _) hU))
    rw [max_eq_right hmax.le] at hgt
    have hcut : R ≤ t * Real.sqrt (height v / T) := by
      rw [Real.sqrt_div (ht_pos v).le, ← mul_div_assoc]
      apply le_trans (le_max_right (1:ℝ) R)
      apply (le_div_iff₀ (Real.sqrt_pos.mpr hT)).mpr
      rw [mul_comm t]
      exact ((div_lt_iff₀ (zero_lt_one.trans hmax)).mp hgt).le
    rw [radialVolume_vanish (hr v _ hβ) hR _ hcut,mul_zero]

end SharpDistanceProfilesRationalPointsSpheres
