/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Plateau

/-!
# Detecting a gap by a strict profile inequality

After the ratio of a consecutive pair has been reached, shortening the
intervals removes points just to the right of the new endpoint. At zero
fraction a permitted center gives a different strict inequality near zero.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

variable {B : Set ℕ} {α β : ℝ}

theorem radial_subset (hα : 0 ≤ α) (hab : α ≤ β) : radial B β ⊆ radial B α := by
  rintro r ⟨k,hk,hl,hu⟩
  refine ⟨k,hk,hl,?_⟩
  rcases hα.eq_or_lt with h|h
  · exact Or.inl h.symm
  exact Or.inr ((hu.resolve_left (h.trans_le hab).ne').trans
    (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr h)
      (Real.sqrt_le_sqrt hab)))

theorem gap_lower (hβ : 0 < β) (hn : (radial B β).Nonempty) {k l : ℕ}
    (hp : ∀ n ∈ B, n ≤ k ∨ l ≤ n) (x : ℝ) :
    min (x - Real.sqrt (2 * k) / Real.sqrt β) (Real.sqrt (2 * l) - x) ≤
      profile B β False x := by
  simp only [profile,ite_false]
  apply (Metric.le_infDist hn).mpr
  rintro y ⟨n,hmem,hlo,hhi⟩
  rw [Real.dist_eq]
  rcases hp n hmem with h|h
  · have hbnd := (hhi.resolve_left hβ.ne').trans
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num : (0:ℝ) ≤ 2)))
          (Real.sqrt_nonneg _))
    exact (min_le_left _ _).trans ((sub_le_sub_left hbnd _).trans (le_abs_self _))
  · have hbnd := (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num : (0:ℝ) ≤ 2))).trans hlo
    exact (min_le_right _ _).trans ((sub_le_sub_right hbnd _).trans
      (by rw [abs_sub_comm]; exact le_abs_self _))

theorem profile_gap (v : primitive d) (hi : (spectrum A v).Infinite)
    (hn : (radial (spectrum A v) β).Nonempty) (n : ℕ) (hα : 0 < α)
    (hab : α < β) (hb : β < 1) (hr : consecutive (spectrum A v) n ≤ α) :
    ∃ r : ℝ, 0 < r ∧ profile (spectrum A v) α False r < profile (spectrum A v) β False r := by
  let p := fun n => n ∈ spectrum A v
  let b := Nat.nth p
  have hm : StrictMono b := Nat.nth_strictMono (p := p) hi
  have hmem (i : ℕ) : b i ∈ spectrum A v := Nat.nth_mem_of_infinite (p := p) hi i
  have hk : 0 < (b n : ℝ) := Nat.cast_pos.mpr (hmem _).1
  have hl : 0 < (b (n+1) : ℝ) := Nat.cast_pos.mpr (hmem _).1
  let a := Real.sqrt (2 * (b n : ℝ))
  have hap : 0 < a := by unfold a; positivity
  have hβ := hα.trans hab
  have hu : a / Real.sqrt β < a / Real.sqrt α :=
    div_lt_div_of_pos_left hap (Real.sqrt_pos.mpr hα) (Real.sqrt_lt_sqrt hα.le hab)
  obtain ⟨r,hlo,hhi⟩ := exists_between hu
  have hra : a ≤ a / Real.sqrt β := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hβ)]
    exact mul_le_of_le_one_right hap.le (Real.sqrt_le_one.mpr hb.le)
  have hnext : a / Real.sqrt α ≤ Real.sqrt (2 * (b (n+1) : ℝ)) := by
    change (b n : ℝ) / b (n+1) ≤ α at hr
    rw [div_le_iff₀ hl] at hr
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hα),← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hgap : ∀ m ∈ spectrum A v, m ≤ b n ∨ b (n+1) ≤ m := by
    intro m h
    have he : b (Nat.count p m) = m := Nat.nth_count (p := p) h
    rcases le_or_gt (Nat.count p m) n with hle|hlt
    · exact Or.inl (he ▸ hm.monotone hle)
    · exact Or.inr ((hm.monotone (Nat.succ_le_of_lt hlt)).trans_eq he)
  refine ⟨r,hap.trans_le (hra.trans hlo.le),?_⟩
  have hm' : r ∈ radial (spectrum A v) α :=
    ⟨b n,hmem n,hra.trans hlo.le,Or.inr hhi.le⟩
  rw [profile_zero False hm']
  exact lt_of_lt_of_le (lt_min (sub_pos.mpr hlo) (sub_pos.mpr (hhi.trans_le hnext)))
    (gap_lower hβ hn hgap r)

end SharpDistanceProfilesRationalPointsSpheres
