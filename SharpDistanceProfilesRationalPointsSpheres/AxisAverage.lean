/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.HopfRay
public import SharpDistanceProfilesRationalPointsSpheres.Criterion

/-!
# Average over the three choices of axis

For each primitive vector exactly one chart keeps its height, and two
double it. Reindexing each sum gives a single identity for all cutoffs.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology
local notation "GZ" => GaussianInt

theorem axis_average (T : ℝ) :
    3 * (∑' v : primitive 2, if (chartScale v : ℝ) * height v ≤ T then (1:ℝ) else 0) =
    (∑' v : primitive 2, if height v ≤ T then (1:ℝ) else 0) +
    2 * (∑' v : primitive 2, if height v ≤ T/2 then (1:ℝ) else 0) := by
  let F (i : Fin 3) (v : primitive 2) : ℝ := if
    (if Even (v.val i.castSucc) then 2 else 1 : ℝ) * height v ≤ T then 1 else 0
  have h (i : Fin 3) : (∑' v : primitive 2,
      if (chartScale v : ℝ) * height v ≤ T then (1:ℝ) else 0) = ∑' v, F i v := by
    choose w ht hs using fun v => reorder_legs v (Equiv.swap 2 i)
    have hi : Function.Involutive w := by
      intro v
      apply Subtype.ext
      funext k
      refine Fin.lastCases ((ht _).trans (ht _)) (fun j => ?_) k
      rw [hs,hs,Equiv.swap_apply_self]
    rw [← (hi.toPerm).tsum_eq]
    refine tsum_congr fun v => ?_
    have hh : height (w v) = height v := by unfold height; rw [ht]
    have hl : (w v).val 2 = v.val i.castSucc := by
      simpa only [Equiv.swap_apply_left] using! hs v 2
    simp [Function.Involutive.toPerm,F,chartScale,hh,hl]
  let s := (finite_section (d := 2) T).toFinset
  have out (v) (hv : v ∉ s) : T < height v := lt_of_not_ge fun e =>
    hv ((finite_section T).mem_toFinset.mpr e)
  have hf (i : Fin 3) : (∑' v, F i v) = ∑ v ∈ s, F i v := by
    apply tsum_eq_sum
    intro v hv
    have hp := ht_pos v
    have he := out v hv
    unfold F
    split_ifs <;> first | rfl | linarith
  rw [show ∀ x : ℝ, 3*x = x+x+x by intro x; ring]
  conv_lhs =>
    lhs; lhs; rw [h 0,hf]
  conv_lhs =>
    lhs; rhs; rw [h 1,hf]
  conv_lhs =>
    rhs; rw [h 2,hf]
  have hu (a : ℝ) (ha : ∀ v : primitive 2, height v ≤ a → height v ≤ T) :
      (∑' v : primitive 2, if height v ≤ a then (1:ℝ) else 0) =
      ∑ v ∈ s, if height v ≤ a then (1:ℝ) else 0 :=
    tsum_eq_sum fun v hv => ite_eq_right fun e => (out v hv).not_ge (ha v e)
  rw [hu T (fun _ => id),hu (T/2) (fun v e => by linarith [ht_pos v]),
    Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  obtain ⟨i,k,hi,hp⟩ := (leg_parity v).2
  have he : 2 * height v ≤ T ↔ height v ≤ T/2 := by constructor <;> intro e <;> linarith
  simp only [F,hp]
  fin_cases i <;> fin_cases k <;> first | exact (hi rfl).elim | (simp [he]; split_ifs <;> ring)

end SharpDistanceProfilesRationalPointsSpheres
