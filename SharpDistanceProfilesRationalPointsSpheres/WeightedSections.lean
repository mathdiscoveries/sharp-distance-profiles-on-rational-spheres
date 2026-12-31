/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Packing

/-!
# Truncated height sums with exponent minus half the dimension

Use square roots of heights as cutoffs. Halving the cutoff produces
a geometric series with ratio at most one half.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


theorem root_count (s : Finset (primitive d)) {Y : ℝ} (hy : 1 ≤ Y)
    (hs : ∀ v ∈ s, Real.sqrt (height v) ≤ Y) :
    (s.card : ℝ) ≤ 5^(d+1) * (Y^d)^2 := by
  have hy2 : 1 ≤ Y^2 := by nlinarith
  have hm : 0 < ⌊Y^2⌋₊ := Nat.floor_pos.mpr hy2
  apply le_trans (section_bound hm s ?_)
  · rw [← pow_mul, mul_comm d 2, pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (Nat.floor_le (sq_nonneg Y)) _) (by positivity)
  intro v hv
  have hh := (Real.sqrt_le_iff.mp (hs v hv)).2
  have he : height v = ((v.val (Fin.last (d+1))).toNat : ℝ) := by
    unfold height
    norm_cast; exact (Int.toNat_of_nonneg v.property.1.le).symm
  rw [he] at hh ⊢
  exact_mod_cast Nat.le_floor hh

theorem root_shell (s : Finset (primitive d)) {Y : ℝ} (hy : 1 ≤ Y)
    (hs : ∀ v ∈ s, Y / 2 < Real.sqrt (height v) ∧ Real.sqrt (height v) ≤ Y) :
    ∑ v ∈ s, ((Real.sqrt (height v))^d)⁻¹ ≤ 5^(d+1) * 2^d * Y^d := by
  have hY : 0 < Y := by linarith
  calc
    _ ≤ ∑ _v ∈ s, ((Y/2)^d)⁻¹ := by
      apply Finset.sum_le_sum
      intro v hv
      exact (inv_le_inv₀ (by have := ht_pos v; positivity) (by positivity)).mpr
        (pow_le_pow_left₀ (by positivity) (hs _ hv).1.le d)
    _ = (s.card : ℝ) * ((Y/2)^d)⁻¹ := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 5^(d+1) * (Y^d)^2 * ((Y/2)^d)⁻¹ :=
      mul_le_mul_of_nonneg_right (root_count s hy (fun v hv => (hs v hv).2)) (by positivity)
    _ = _ := by rw [div_pow]; field_simp

theorem weighted_section (hd : 1 ≤ d) (s : Finset (primitive d)) {Y : ℝ} (hy : 0 ≤ Y)
    (hs : ∀ v ∈ s, Real.sqrt (height v) ≤ Y) :
    ∑ v ∈ s, ((Real.sqrt (height v))^d)⁻¹ ≤ 2 * (5^(d+1) * 2^d) * Y^d := by
  obtain ⟨n,hn⟩ := exists_nat_gt Y
  induction n generalizing Y s with
  | zero => norm_num at hn; linarith
  | succ n ih =>
    by_cases hY : 1 ≤ Y
    · have hn' : Y/2 < n := by
        push_cast at hn
        by_cases h : n = 0
        · subst n; norm_num at hn; linarith
        have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
        linarith
      rw [← Finset.sum_filter_add_sum_filter_not s
        (fun v => Real.sqrt (height v) ≤ Y/2)]
      apply le_trans (add_le_add (ih _ (by positivity : 0 ≤ Y/2)
        (fun v hv => (Finset.mem_filter.mp hv).2) hn') (root_shell _ hY (by
          intro v hv
          obtain ⟨hm,hg⟩ := Finset.mem_filter.mp hv
          exact ⟨lt_of_not_ge hg, hs v hm⟩)))
      have h2 : (2:ℝ) ≤ 2^d := by
        simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd
      have hle : (Y/2)^d ≤ Y^d/2 := by
        rw [div_pow]
        exact div_le_div_of_nonneg_left (by positivity) (by norm_num) h2
      nlinarith only [mul_le_mul_of_nonneg_left hle
        (by positivity : (0:ℝ) ≤ 5^(d+1)*2^d)]
    · have he : s = ∅ := Finset.eq_empty_of_forall_notMem fun v hv =>
        hY ((Real.one_le_sqrt.mpr (ht_one v)).trans (hs _ hv))
      rw [he,Finset.sum_empty]
      positivity

end SharpDistanceProfilesRationalPointsSpheres
