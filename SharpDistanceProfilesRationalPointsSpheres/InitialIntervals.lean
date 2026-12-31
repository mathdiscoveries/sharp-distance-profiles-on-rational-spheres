/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Distribution
public import SharpDistanceProfilesRationalPointsSpheres.RadialIdentity

/-!
# Initial intervals of a weighted radial volume

For positive levels the superlevel set in the scaled height variable
is an initial interval. Its endpoint controls the continuous integral
and the discrete height section, including possible ties.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


theorem initial_interval (hd : 1 ≤ d) {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    {f : ℝ → ℝ} (hm : AntitoneOn f (Ioi 0))
    (hb : ∀ s : ℝ, 0 < s → f s ≤ B / s^d) (hz : ∀ s : ℝ, R ≤ s → f s = 0)
    {y : ℝ} (hy : 0 < y) :
    ∃ b ∈ Icc 0 R, y*b^d ≤ B ∧
      Ioo 0 b ⊆ {s | 0 < s ∧ y < f s} ∧ {s | 0 < s ∧ y < f s} ⊆ Ioc 0 b := by
  let S := insert 0 {s | 0 < s ∧ y < f s}
  have hn : S.Nonempty := ⟨0,mem_insert _ _⟩
  have hu : R ∈ upperBounds S := by
    rintro s (rfl|⟨_,h⟩)
    · exact hR
    exact le_of_not_ge fun h' => h.not_ge ((hz s h').le.trans hy.le)
  have hl := isLUB_csSup hn (show BddAbove S from ⟨R,hu⟩)
  have h0 := hl.1 (mem_insert 0 _)
  refine ⟨sSup S,⟨h0,hl.2 hu⟩,?_,?_,fun _ hs => ⟨hs.1,hl.1 (mem_insert_of_mem 0 hs)⟩⟩
  · have hs : S ⊆ {s : ℝ | y*s^d ≤ B} := by
      rintro s (rfl|⟨hs,h⟩)
      · simp [zero_pow (by omega : d ≠ 0),hB]
      exact (le_div_iff₀ (pow_pos hs d)).mp (h.le.trans (hb s hs))
    exact closure_minimal hs (isClosed_le (continuous_const.mul (continuous_id.pow _))
      continuous_const) (hl.mem_closure hn)
  · intro s hs
    obtain ⟨t,ht,hst⟩ := hl.exists_between hs.2
    rcases ht with rfl | ⟨ht,ht'⟩
    · exact False.elim (hs.1.not_ge hst.1.le)
    exact ⟨hs.1,ht'.trans_le (hm hs.1 ht hst.1.le)⟩

theorem initial_heights {i : Set (primitive d)} {X b : ℝ} (hX : 0 < X) (hb : 0 ≤ b)
    {S : Set ℝ} (hl : Ioo 0 b ⊆ S) (hu : S ⊆ Ioc 0 b) :
    {v ∈ i | height v < X*b^2} ⊆ {v ∈ i | Real.sqrt (height v / X) ∈ S} ∧
    {v ∈ i | Real.sqrt (height v / X) ∈ S} ⊆ {v ∈ i | height v ≤ X*b^2} := by
  constructor
  · rintro v ⟨hi,hv⟩
    have h := div_pos (ht_pos v) hX
    refine ⟨hi,hl ⟨Real.sqrt_pos.mpr h,?_⟩⟩
    rw [Real.sqrt_lt h.le hb,div_lt_iff₀ hX,mul_comm]
    exact hv
  · rintro v ⟨hi,hv⟩
    refine ⟨hi,?_⟩
    rw [mul_comm,← div_le_iff₀ hX,← Real.sqrt_le_left hb]
    exact (hu hv).2

end SharpDistanceProfilesRationalPointsSpheres
