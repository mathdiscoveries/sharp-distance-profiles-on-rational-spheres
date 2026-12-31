/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Criterion

/-!
# Large radial values in the binary problem

The levels one more than a square give an unbounded sequence of
endpoints with consecutive gaps at most two. A profile exceeding one
must lie before the first endpoint.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


theorem square_successor {j : ℕ} (hj : 3 ≤ j) (v : primitive 2) (m : ℕ) :
    m^2+1 ∈ spectrum (legClasses j) v := by
  rcases Nat.even_or_odd m with ⟨a,ha⟩|⟨a,ha⟩
  · have hn : Odd (m^2+1) := ⟨2*a^2,by rw [ha]; ring⟩
    simpa using first_rows j hj v 0 _ (by decide) (by positivity) hn ⟨m,1,by simp⟩
  · let q := 2*(a^2+a)+1
    have ho : Odd q := ⟨a^2+a,rfl⟩
    have he : m^2+1 = 2^1*q := by rw [ha]; unfold q; ring
    rw [he]
    apply first_rows j hj v 1 q (by decide) (by unfold q; positivity) ho
    exact ⟨a,(a:ℤ)+1,by unfold q; push_cast; ring⟩

theorem binary_profile {j : ℕ} (hj : 3 ≤ j) (v : primitive 2) {β r : ℝ}
    (hβ : β ∈ Ico (0:ℝ) 1) (e : Prop)
    (h : 1 < profile (spectrum (legClasses j) v) β e r) :
    profile (spectrum (legClasses j) v) β e r ≤ Real.sqrt 2 - r := by
  let f (m : ℕ) := Real.sqrt (2*((m:ℝ)^2+1))
  have hs (m : ℕ) : f m ^ 2 = 2*((m:ℝ)^2+1) := Real.sq_sqrt (by positivity)
  have hf (m : ℕ) : 0 ≤ f m := Real.sqrt_nonneg _
  have hl (m : ℕ) : (m:ℝ) ≤ f m := by nlinarith [hs m,hf m]
  have hp (m : ℕ) : profile (spectrum (legClasses j) v) β e r ≤ |r-f m| := by
    have hm : f m ∈ radial (spectrum (legClasses j) v) β := by
      refine ⟨_,square_successor hj v m,?_,?_⟩
      · simp [f]
      push_cast
      rcases hβ.1.eq_or_lt with h0|h0
      · exact .inl h0.symm
      right
      exact (le_div_iff₀ (Real.sqrt_pos_of_pos h0)).mpr
        (mul_le_of_le_one_right (hf m) (Real.sqrt_le_one.mpr hβ.2.le))
    rw [← Real.dist_eq]
    apply Metric.infDist_le_dist_of_mem
    split
    · exact mem_insert_of_mem _ hm
    · exact hm
  have h0 : r ≤ f 0 := by
    by_contra! hr
    have H (m : ℕ) : f m < r := by
      induction m with
      | zero => exact hr
      | succ m ih =>
        have h' := h.trans_le (hp m)
        have h'' := h.trans_le (hp (m+1))
        rw [abs_of_pos (sub_pos.mpr ih)] at h'
        have hgap : f (m+1) ≤ f m + 2 := by
          have hs' := hs (m+1)
          push_cast at hs'
          nlinarith [hf m,hs m,hl m]
        rw [lt_abs] at h''
        rcases h'' with h''|h'' <;> linarith
    obtain ⟨m,hm⟩ := exists_nat_gt r
    exact hm.not_ge ((hl m).trans (H m).le)
  have H := hp 0
  rw [abs_of_nonpos (sub_nonpos.mpr h0),neg_sub] at H
  simpa [f] using H

end SharpDistanceProfilesRationalPointsSpheres
