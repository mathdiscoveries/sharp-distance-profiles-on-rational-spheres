/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Directions
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Packing primitive directions

Count finite sections by placing equally spaced copies of all directions
on concentric spheres. This saves one power of the height cutoff in the
ambient volume estimate.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open Metric
local notation "E" => EuclideanSpace ℝ (Fin (d+1))

theorem direction_norm (v : primitive d) : ‖direction v‖ = 1 := by
  simpa [mem_sphere] using direction_sphere v

theorem direction_spacing {X : ℝ} {v w : primitive d} (hv : height v ≤ X)
    (hw : height w ≤ X) (hne : v ≠ w) : 1 ≤ X * dist (direction v) (direction w) := by
  have hX := (ht_pos v).trans_le hv
  have hp : (1:ℝ) ≤ pairing v w := by
    exact_mod_cast (show (1:ℤ) ≤ pairing v w from positive_pairing hne)
  have hh : height v * height w ≤ X^2 :=
    (mul_le_mul hv hw (ht_pos w).le hX.le).trans_eq (sq X).symm
  have hsq : 1 ≤ (X * dist (direction v) (direction w))^2 := by
    rw [mul_pow, chord_pairing, ← mul_div_assoc, le_div_iff₀ (mul_pos (ht_pos v) (ht_pos w))]
    nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg X)]
  nlinarith [mul_nonneg hX.le (dist_nonneg (x := direction v) (y := direction w))]

theorem ball_packing {ι : Type} [Fintype ι] (f : ι → E) {R : ℝ} (hR : 0 < R)
    (hb : ∀ i, ‖f i‖ + 1 ≤ R) (hs : ∀ i j, i ≠ j → 2 ≤ dist (f i) (f j)) :
    (Fintype.card ι : ℝ) ≤ R^(d+1) := by
  have hd : Pairwise (fun i j => Disjoint (ball (f i) 1) (ball (f j) 1)) :=
    fun i j h => ball_disjoint_ball (by norm_num; exact hs i j h)
  have hu : (⋃ i, ball (f i) 1) ⊆ ball (0 : E) R := by
    apply iUnion_subset
    intro i x hx
    rw [mem_ball] at hx ⊢
    have ht := dist_triangle x (f i) 0
    rw [dist_zero_right (f i)] at ht
    linarith [hb i]
  have hm := measureReal_mono (μ := volume) hu measure_ball_lt_top.ne
  rw [measureReal_iUnion_fintype (f := fun i => ball (f i) 1) hd
    (fun _ => measurableSet_ball) (fun _ => measure_ball_lt_top.ne)] at hm
  simp_rw [Measure.addHaar_real_ball_center volume (f _) 1] at hm
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, measureReal_def,
    measureReal_def, Measure.addHaar_ball_of_pos volume 0 hR, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin] at hm
  exact le_of_mul_le_mul_right hm (ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne'
    measure_ball_lt_top.ne)

theorem section_bound {m : ℕ} (hm : 0 < m) (s : Finset (primitive d))
    (hs : ∀ v ∈ s, height v ≤ m) :
    (s.card : ℝ) ≤ 5^(d+1) * (m : ℝ)^d := by
  let f := fun a : s × Fin m => (2 * ((m:ℝ) + a.2.val)) • direction a.1.val
  have hnorm (a : s × Fin m) : ‖f a‖ = 2 * ((m:ℝ) + a.2.val) := by
    simp [f,norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (m:ℝ) + a.2.val by positivity),
      direction_norm]
  have hsep : ∀ i j, i ≠ j → 2 ≤ dist (f i) (f j) := by
    rintro ⟨v,i⟩ ⟨w,j⟩ h
    by_cases hij : i = j
    · subst j
      have hvw : v.val ≠ w.val := fun he => h (Prod.ext (Subtype.ext he) rfl)
      have he := direction_spacing (hs _ v.property) (hs _ w.property) hvw
      dsimp only [f]
      rw [dist_smul₀,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val)
        (dist_nonneg (x := direction v.val) (y := direction w.val))]
    have hl := abs_norm_sub_norm_le (f (v,i)) (f (w,j))
    rw [hnorm,hnorm, ← dist_eq_norm] at hl
    apply le_trans _ hl
    rw [le_abs]
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => hij (Fin.ext e)) with hh | hh
    · right
      have he : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast hh
      dsimp only
      linarith
    · left
      have he : (j.val:ℝ) + 1 ≤ i.val := by exact_mod_cast hh
      dsimp only
      linarith
  have hb : ∀ i, ‖f i‖ + 1 ≤ 5 * (m:ℝ) := by
    intro i
    rw [hnorm]
    have he : (i.2.val:ℝ) + 1 ≤ m := by exact_mod_cast i.2.isLt
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h := ball_packing f (by positivity) hb hsep
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.cast_mul,
    mul_pow, pow_succ (m:ℝ), ← mul_assoc] at h
  exact le_of_mul_le_mul_right h (by positivity)

end SharpDistanceProfilesRationalPointsSpheres
