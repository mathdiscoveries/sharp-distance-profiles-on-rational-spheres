/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Bands
public import SharpDistanceProfilesRationalPointsSpheres.TailBounds
public import SharpDistanceProfilesRationalPointsSpheres.FiniteOrbits

/-!
# Stability of the finite profile sum

A shift of the tail parameter is multiplied by the square root of the
height fraction. On the support this factor is at most the support radius
divided by the smaller level. The weighted section bound handles the sum.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


theorem tail_shift (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {ρ : ℝ} (hρ : ρ ∈ Ico (0:ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T → ∀ L ∈ Icc 0 (ρ*T), ∀ s t : ℝ, 0 < s → s ≤ t →
      tailSum A L T s - tailSum A L T t ≤ C * (t-s) / s^(d+1) := by
  obtain ⟨R,hR,hr⟩ := uniform_ray hd hN ha (finite_orbits d hN) hρ
  obtain ⟨C,hC,h⟩ := volume_shift d hR
  refine ⟨2 * (5^(d+1)*2^d) * R^d * C * R,by positivity,?_⟩
  intro T hT L hL s t hs hst
  have hβ : L/T ∈ Icc 0 ρ := ⟨div_nonneg hL.1 hT.le,(div_le_iff₀ hT).mpr hL.2⟩
  have hΔ := sub_nonneg.mpr hst
  let V := fun (v : primitive d) (a : ℝ) =>
    radialVolume d (spectrum A v) (L/T) (inWindow A L T v) (a * Real.sqrt (height v / T))
  have hz (v : primitive d) (hcut : R ≤ s * Real.sqrt (height v / T)) :
      V v s - V v t = 0 := by
    have hcut' := hcut.trans (mul_le_mul_of_nonneg_right hst (Real.sqrt_nonneg _))
    unfold V
    rw [radialVolume_vanish (hr v _ hβ) hR _ hcut,
        radialVolume_vanish (hr v _ hβ) hR _ hcut',sub_zero]
  have hdiff (v : primitive d) : V v s - V v t ≤ C * ((t-s) * (R/s)) := by
    rcases le_total R (s * Real.sqrt (height v / T)) with hv|hv
    · rw [hz v hv]
      positivity
    apply (h _ _ (hr v _ hβ) _ _ _ (by positivity)
      (mul_le_mul_of_nonneg_right hst (Real.sqrt_nonneg _))).trans
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((le_div_iff₀ hs).mpr (by rwa [mul_comm])) hΔ) hC
  rw [tail_as_sum,tail_as_sum,← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  apply le_trans (supported_sum hd _ _ (Y := R * Real.sqrt T / s)
    (C := ((Real.sqrt T)^d)⁻¹ * (C * ((t-s) * (R/s)))) (by positivity) (by positivity) ?_ ?_)
  · rw [div_pow,mul_pow,pow_succ s]
    have hroot := Real.sqrt_pos.mpr hT
    field_simp
    exact le_rfl
  · intro v
    rw [root_factor v hT,mul_assoc]
    have hv := ht_pos v
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdiff v) (by positivity))
      (by positivity)
  · intro v _ hgt
    have hcut : R ≤ s * Real.sqrt (height v / T) := by
      rw [Real.sqrt_div (ht_pos v).le, ← mul_div_assoc]
      apply (le_div_iff₀ (Real.sqrt_pos.mpr hT)).mpr
      rw [mul_comm s]
      exact ((div_lt_iff₀ hs).mp hgt).le
    exact mul_eq_zero_of_right _ (hz v hcut)

end SharpDistanceProfilesRationalPointsSpheres
