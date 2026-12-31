/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.PowerLevels
public import SharpDistanceProfilesRationalPointsSpheres.TailCompare
public import SharpDistanceProfilesRationalPointsSpheres.FiniteOrbits

/-!
# The finite profile sum on the power scale

Rescaling the tail level by the square root of the height ceiling
cancels its contribution to the transverse radius.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


theorem height_factor (d : ℕ) {p h T : ℝ} (hh : 0 < h) (hT : 0 < T) (J : ℝ) :
    Real.sqrt T ^ d * ((h*T)^(-(d:ℝ)/2) * (J / Real.sqrt h ^ p)) =
      h ^ (-((d:ℝ)+p)/2) * J := by
  rw [Real.mul_rpow hh.le hT.le,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast hT.le,← Real.rpow_mul hh.le,
    show -((d:ℝ)+p)/2 = -(d:ℝ)/2 - 1/2*p by ring,Real.rpow_sub hh]
  rw [show -(d:ℝ)/2 = -(1/2*d) by ring,Real.rpow_neg hT.le]
  have ht := Real.rpow_pos_of_pos hT (1/2*d)
  field_simp

theorem integrated_signal (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {α p T : ℝ} (hα : α ∈ Ico (0:ℝ) 1) (hp : 0 < p) (hT : 0 < T) :
    IntegrableOn (fun u : ℝ =>
      Real.sqrt T ^ d * tailSum A (α*T) T (Real.sqrt T * u ^ p⁻¹)) (Ioi 0) ∧
    (∫ u in Ioi (0:ℝ), Real.sqrt T ^ d * tailSum A (α*T) T (Real.sqrt T * u ^ p⁻¹)) =
      ∑ v ∈ (finite_section (d := d) T).toFinset, height v ^ (-((d:ℝ)+p)/2) *
        radialMoment d (spectrum A v) α (inWindow A (α*T) T v) p := by
  have hx (u : ℝ) (v : primitive d) :
      Real.sqrt T * u ^ p⁻¹ * Real.sqrt (height v / T) = u ^ p⁻¹ * Real.sqrt (height v) := by
    rw [Real.sqrt_div (ht_pos v).le]
    have ht := Real.sqrt_pos.2 hT
    field_simp
  obtain ⟨R,hR,hr⟩ := uniform_ray hd hN ha (finite_orbits d hN) hα
  have hv (v : primitive d) := power_levels d (hr v α ⟨hα.1,le_rfl⟩) hR hp
    (Real.sqrt_pos.2 (ht_pos v)) (inWindow A (α*T) T v)
  simp_rw [tail_as_sum,hx,mul_div_cancel_right₀ α hT.ne']
  constructor
  · apply Integrable.const_mul
    exact integrable_finsetSum _ fun v _ => (hv v).1.const_mul _
  · rw [integral_const_mul,integral_finsetSum _ (fun v _ => (hv v).1.const_mul _),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [integral_const_mul,(hv v).2,height_factor d (ht_pos v) hT]

end SharpDistanceProfilesRationalPointsSpheres
