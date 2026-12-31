/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Uniform

/-!
# The constant region of the tail coefficient

Below every consecutive ratio the intervals overlap. At positive fixed
fractions the cutoff is infinite, so the common radial set gives the same
integrand in every orbit.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


theorem overlapping_intervals (v : primitive d) (hi : (spectrum A v).Infinite)
    {β : ℝ} (hb : 0 < β) (h : β ∈ lowerBounds (ratios A)) :
    radial (spectrum A v) β = radial (spectrum A v) 0 := by
  ext x
  constructor
  · rintro ⟨k,hk,hx,_⟩
    exact ⟨k,hk,hx,Or.inl rfl⟩
  rintro ⟨k,hk,hx,_⟩
  by_contra hn
  let p := fun n => n ∈ spectrum A v
  let b := Nat.nth p
  have hm : StrictMono b := Nat.nth_strictMono (p := p) hi
  have hmem (n : ℕ) : b n ∈ spectrum A v := Nat.nth_mem_of_infinite (p := p) hi n
  have hall (n : ℕ) : Real.sqrt (2 * (b n : ℝ)) ≤ x := by
    induction n with
    | zero =>
      have h0 : b 0 ≤ k := (hm.monotone (Nat.zero_le (Nat.count p k))).trans_eq
        (Nat.nth_count (p := p) hk)
      exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr h0) (by norm_num : (0 : ℝ) ≤ 2))).trans hx
    | succ n ih =>
      have he : Real.sqrt (2 * (b n : ℝ)) / Real.sqrt β < x := lt_of_not_ge
        fun hle => hn ⟨b n,hmem n,ih,Or.inr hle⟩
      have hne : 0 < (b (n+1) : ℝ) := Nat.cast_pos.mpr (hmem _).1
      have hr : β ≤ (b n : ℝ) / b (n+1) := h ⟨v,n,rfl⟩
      have hm' := (le_div_iff₀ hne).mp hr
      refine le_trans ?_ he.le
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hb),← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      nlinarith
  obtain ⟨n,hn'⟩ := exists_nat_gt (x^2)
  have hle := (Real.sqrt_le_iff.mp (hall n)).2
  have hl : (n : ℝ) ≤ b n := Nat.cast_le.mpr (hm.id_le n)
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- This equality is for the same extended cutoff on both sides, including at zero. -/
theorem plateau_integral (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {β : ℝ} (hb : 0 < β) (h : β ∈ lowerBounds (ratios A)) (lam : ℝ≥0∞) :
    tailK A β lam = tailK A 0 lam := by
  unfold tailK
  congr 1
  apply tsum_congr
  intro i
  have he := overlapping_intervals _ (spectrum_infinite hd hN ha i.property.choose) hb h
  have hp : profile (spectrum A i.property.choose) β = profile (spectrum A i.property.choose) 0 := by
    funext e r
    unfold profile
    rw [he]
  simp only [kernelTerm,radialVolume,hp]

theorem fixed_plateau (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {θ : ℝ} (hθ : θ ∈ lowerBounds (ratios A)) :
    ∀ α ∈ Ioc 0 θ, fixedK A α = fixedK A θ := by
  intro α hα
  have ht := hα.1.trans_le hα.2
  have hl : α ∈ lowerBounds (ratios A) := fun _ hx => hα.2.trans (hθ hx)
  rw [fixedK, fixedK, ite_eq_right hα.1.ne', ite_eq_right ht.ne',
    plateau_integral hd hN ha hα.1 hl, plateau_integral hd hN ha ht hθ]

end SharpDistanceProfilesRationalPointsSpheres
