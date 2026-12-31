/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Profiles
public import Mathlib.Order.Filter.Finite

/-!
# Closest radial targets

Near any fixed radius only finitely many pairing values can contribute.
A closest target therefore exists. Its distance from the origin is
controlled by the observation radius and the start of the radial ray.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology

theorem radial_closed (B : Set ℕ) (β : ℝ) : IsClosed (radial B β) := by
  apply isClosed_iff_frequently.mpr
  intro x hx
  let I := B ∩ Iic ⌊(x+1)^2⌋₊
  have hi : I.Finite := (finite_Iic _).subset inter_subset_right
  have hf : ∃ᶠ y in 𝓝 x, ∃ n ∈ I, Real.sqrt (2*n) ≤ y ∧
      (β = 0 ∨ y ≤ Real.sqrt (2*n) / Real.sqrt β) := by
    apply (hx.and_eventually (gt_mem_nhds (show x < x+1 by linarith))).mono
    rintro y ⟨⟨n,hn,hl,hu⟩,hy⟩
    have hb := (Real.sqrt_le_iff.mp (hl.trans hy.le)).2
    exact ⟨n,⟨hn,Nat.le_floor (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩,hl,hu⟩
  obtain ⟨n,hn,h⟩ := hi.frequently_exists.mp hf
  refine ⟨n,hn.1,isClosed_iff_frequently.mp isClosed_Ici x (h.mono fun _ hy => hy.1),?_⟩
  by_cases he : β = 0
  · exact Or.inl he
  exact Or.inr (isClosed_iff_frequently.mp isClosed_Iic x
    (h.mono fun _ hy => hy.2.resolve_left he))

theorem closest_radius {B : Set ℕ} {β R y : ℝ} (hr : Ici R ⊆ radial B β)
    (hR : 0 ≤ R) (e : Prop) (hy : 0 ≤ y) :
    (e ∧ profile B β e y = y) ∨
      ∃ r ∈ radial B β, r ≤ y+R ∧ profile B β e y = |y-r| := by
  let S := if e then insert 0 (radial B β) else radial B β
  have hs : IsClosed S := by
    unfold S
    split
    · rw [← singleton_union]
      exact isClosed_singleton.union (radial_closed B β)
    · exact radial_closed B β
  have hn : S.Nonempty := by
    refine ⟨R,?_⟩
    unfold S
    split
    · exact mem_insert_of_mem _ (hr self_mem_Ici)
    · exact hr self_mem_Ici
  obtain ⟨r,hm,he⟩ := hs.exists_infDist_eq_dist hn y
  rw [Real.dist_eq] at he
  change profile B β e y = |y-r| at he
  have h : (e ∧ r = 0) ∨ r ∈ radial B β := by
    unfold S at hm
    split at hm
    · rcases hm with h|h
      · exact Or.inl ⟨by assumption,h⟩
      · exact Or.inr h
    · exact Or.inr hm
  rcases h with ⟨h,rfl⟩|h
  · exact Or.inl ⟨h,by simpa [abs_of_nonneg hy] using he⟩
  exact Or.inr ⟨r,h,by linarith [neg_le_abs (y-r),profile_bound hr hR e hy],he⟩

/-- Recover the height on a pairing layer from its scaled chord. -/
theorem radius_height {v : primitive d} {L T r F : ℝ}
    (hT : 0 < T) (hL : 0 ≤ L) (hr : r ∈ radial (spectrum A v) (L/T)) (hf : r ≤ F) :
    ∃ n ∈ spectrum A v, 2 * (n : ℝ) ≤ F^2 ∧
      ∃ k ∈ Icc L T, 0 < k ∧ 2*T ≤ F^2*k ∧ r^2*k = 2*(n : ℝ)*T := by
  obtain ⟨n,hn,hl,hu⟩ := hr
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn.1)
  have h2 := (Real.sqrt_le_iff.mp hl).2
  have hr0 : 0 < r := lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith)) hl
  have hrf := (sq_le_sq₀ hr0.le (hr0.le.trans hf)).mpr hf
  let k := 2 * (n : ℝ) * T / r^2
  have hk : 0 < k := by unfold k; positivity
  have he : r^2 * k = 2*(n : ℝ)*T := by unfold k; field_simp
  refine ⟨n,hn,h2.trans hrf,k,⟨?_,?_⟩,hk,?_,he⟩
  · apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hr0)).mp
    rw [he]
    rcases hu with hu|hu
    · have : L = 0 := (div_eq_zero_iff.mp hu).resolve_right hT.ne'
      rw [this,mul_zero]
      positivity
    have hb : 0 < L/T := by
      refine lt_of_le_of_ne (div_nonneg hL hT.le) ?_
      intro hz
      rw [← hz,Real.sqrt_zero,div_zero] at hu
      exact hr0.not_ge hu
    have hs := (le_div_iff₀ (Real.sqrt_pos.mpr hb)).mp hu
    have ht := (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mpr hs
    rw [mul_pow,Real.sq_sqrt hb.le,Real.sq_sqrt (by positivity),← mul_div_assoc] at ht
    exact (div_le_iff₀ hT).mp ht
  · apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hr0)).mp
    rw [he]
    exact mul_le_mul_of_nonneg_right h2 hT.le
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hrf hk.le)
    rw [he]
    nlinarith

end SharpDistanceProfilesRationalPointsSpheres
