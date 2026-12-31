/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.GaussianSeries
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The mass outside the Gaussian units

Pairing adjacent terms after the initial one gives the upper bound
on Catalan's constant used in the contraction estimate.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology
local notation "GZ" => GaussianInt


theorem catalan_odd_pair (n : ℕ) : catalanTerm (2*n+1) + catalanTerm (2*n+1+1) ≤ 0 := by
  unfold catalanTerm
  rw [pow_succ (-1:ℝ) (2*n+1),pow_succ (-1:ℝ) (2*n),pow_mul]
  push_cast
  norm_num
  field_simp
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem catalan_upper : (∑' l, catalanTerm l) ≤ 1 := by
  have hs : Summable (fun n => catalanTerm (n+1)) :=
    catalan_summable.comp_injective (fun _ _ h => Nat.succ.inj h)
  have he : Summable (fun n => catalanTerm (2*n+1)) :=
    hs.comp_injective (show Function.Injective (fun n : ℕ => 2*n) by intro i j h; dsimp at h; omega)
  have ho : Summable (fun n => catalanTerm (2*n+1+1)) :=
    hs.comp_injective (show Function.Injective (fun n : ℕ => 2*n+1) by intro i j h; dsimp at h; omega)
  rw [catalan_summable.tsum_eq_zero_add]
  have h0 : catalanTerm 0 = 1 := by norm_num [catalanTerm]
  rw [h0, add_le_iff_nonpos_right]
  have ht := tsum_even_add_odd (f := fun n => catalanTerm (n+1)) he ho
  rw [← ht,← he.tsum_add ho]
  exact tsum_nonpos catalan_odd_pair

theorem gaussian_mass_bound : 4 * ((∑' l, catalanTerm l) * (Real.pi^2 / 6)) < 8 := by
  have h : Real.pi ^ 2 < 12 := by nlinarith [Real.pi_lt_d2,Real.pi_pos]
  nlinarith [mul_le_mul_of_nonneg_right catalan_upper (sq_nonneg Real.pi)]

end SharpDistanceProfilesRationalPointsSpheres
