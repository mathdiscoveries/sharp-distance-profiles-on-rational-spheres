/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Gaps
public import SharpDistanceProfilesRationalPointsSpheres.RadialIdentity

/-!
# Intervals between consecutive integer radii

On a fixed short interval starting at the square root of an odd integer,
every spectrum has a uniform lower profile bound for fractions sufficiently
close to one. Both the interval length and the bound are inversely
proportional to its left endpoint.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology

theorem integer_gap_width (n : ℕ) {R : ℝ} (h : R = Real.sqrt (2 * (n:ℝ) + 1)) :
    Real.sqrt (2 * (n:ℝ)) < R - 1/(8*R) ∧
    R + 2*(1/(8*R)) ≤ Real.sqrt (2 * ((n+1:ℕ):ℝ)) := by
  have hR : 1 ≤ R := h.symm ▸ Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hsq : R^2 = 2 * n + 1 := by rw [h,Real.sq_sqrt (by positivity)]
  have hp := zero_lt_one.trans_le hR
  have he : R * (1/(8*R)) = 1/8 := by field_simp
  have hu : 1/(8*R) ≤ 1/8 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hn : 0 ≤ 1/(8*R) := by positivity
  constructor
  · rw [Real.sqrt_lt (by linarith)]
    nlinarith [sq_nonneg (1/(8*R))]
    linarith
  · apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
    push_cast
    nlinarith [mul_nonneg hn (sub_nonneg.mpr hu)]

theorem integer_gap_eventually (n : ℕ) {R : ℝ} (h : R = Real.sqrt (2 * (n:ℝ) + 1)) :
    ∀ᶠ β in 𝓝[<] (1:ℝ), ∀ B : Set ℕ, (radial B β).Nonempty →
      ∀ r ∈ Icc R (R + 1/(8*R)), 1/(8*R) ≤ profile B β False r := by
  obtain ⟨hl,hu⟩ := integer_gap_width n h
  have ht : Tendsto (fun β : ℝ => Real.sqrt (2 * (n:ℝ)) / Real.sqrt β)
      (𝓝[<] 1) (𝓝 (Real.sqrt (2 * (n:ℝ)))) := by
    have hs : Tendsto Real.sqrt (𝓝[<] (1:ℝ)) (𝓝 (Real.sqrt 1)) :=
      Real.continuous_sqrt.continuousWithinAt
    simpa only [Real.sqrt_one,div_one] using! (tendsto_const_nhds (x := Real.sqrt (2 * (n:ℝ)))).div hs (by simp)
  filter_upwards [ht.eventually (gt_mem_nhds hl),
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with β hb hβ
  intro B hn r hr
  have hsep : ∀ m ∈ B, m ≤ n ∨ n+1 ≤ m := fun m _ => by omega
  apply le_trans _ (gap_lower hβ hn hsep r)
  change Real.sqrt (2 * (n:ℝ)) / Real.sqrt β < R - 1/(8*R) at hb
  exact le_min (by linarith [hr.1]) (by linarith [hr.2])

theorem integer_gap_mass (hd : 1 ≤ d) (n : ℕ) {R : ℝ} (h : R = Real.sqrt (2 * (n:ℝ) + 1))
    {f : ℝ → ℝ} (hf : IntegrableOn f (Icc R (R + 1/(8*R))))
    (hl : ∀ r ∈ Icc R (R + 1/(8*R)), R^(d-1) * (1/(8*R))^d ≤ f r) :
    (1 / (2 * 8^(d+1))) * (1 / ((n:ℝ)+1)) ≤ ∫ r in Icc R (R + 1/(8*R)), f r := by
  have hp : 0 < R := by rw [h]; positivity
  have hsq : R^2 = 2 * n + 1 := by rw [h,Real.sq_sqrt (by positivity)]
  apply le_trans _ (setIntegral_mono_on (integrableOn_const (by simp)) hf measurableSet_Icc hl)
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith [show 0 < 1/(8*R) by positivity]),
    add_sub_cancel_left,smul_eq_mul]
  calc
    _ = 1 / (8^(d+1) * (2*((n:ℝ)+1))) := by field_simp
    _ ≤ 1 / (8^(d+1) * R^2) := by
      gcongr
      linarith
    _ = _ := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      rw [Nat.succ_sub_one]
      simp only [pow_succ,mul_pow,div_pow,one_pow]
      field_simp

end SharpDistanceProfilesRationalPointsSpheres
