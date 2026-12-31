/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Cone
public import Mathlib.Analysis.PSeries

/-!
# Positivity of the binary normalization

Compare absolute values with the odd-index part of the inverse square
series and pair neighboring terms for strict positivity.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

theorem catalan_summable : Summable catalanTerm := by
  have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
    (show Function.Injective (fun n : ℕ => 2*n+1) by intro i j he; dsimp at he; omega)
  apply Summable.of_norm
  apply h.congr
  intro n
  simp [catalanTerm,Real.norm_eq_abs,abs_of_nonneg (by positivity :
    (0 : ℝ) ≤ 2*n + 1)]

theorem catalan_pos : 0 < ∑' n, catalanTerm n := by
  have he : Summable (fun n => catalanTerm (2*n)) :=
    catalan_summable.comp_injective (show Function.Injective (fun n : ℕ => 2*n) by intro i j he; dsimp at he; omega)
  have ho : Summable (fun n => catalanTerm (2*n+1)) :=
    catalan_summable.comp_injective (show Function.Injective (fun n : ℕ => 2*n+1) by intro i j he; dsimp at he; omega)
  have hp (n : ℕ) : 0 < catalanTerm (2*n) + catalanTerm (2*n+1) := by
    unfold catalanTerm
    rw [pow_succ (-1 : ℝ) (2*n),pow_mul]
    push_cast
    norm_num
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [← tsum_even_add_odd he ho,← he.tsum_add ho]
  exact (hp 0).trans_le ((he.add ho).le_tsum 0 (fun i _ => (hp i).le))

end SharpDistanceProfilesRationalPointsSpheres
