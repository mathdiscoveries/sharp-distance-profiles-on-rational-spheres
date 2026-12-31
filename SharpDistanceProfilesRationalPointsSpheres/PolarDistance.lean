/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.PolarCoordinates
public import SharpDistanceProfilesRationalPointsSpheres.PolarHeights

/-!
# Exact distances at the six poles

A maximal candidate above half the cutoff beats or ties every deficit
of at least two. The height comparison for unit deficits then gives the
exact minimum, simultaneously at all signed coordinate poles.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "S₂" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

theorem polar_minimum {j H : ℕ} {L T : ℝ} (hh : IsGreatest (polarHeights j T) H)
    (hl : L ≤ H) (ht : T ≤ 2*(H : ℝ)) (x : S₂) (hp : x ∈ poles) :
    nearest (legClasses j) L T x = ENNReal.ofReal (Real.sqrt (2 / (H : ℝ))) := by
  obtain ⟨i,y,hy,hx⟩ := hp
  obtain ⟨s,hs,rfl⟩ : ∃ s : ℤ, s^2 = 1 ∧ y = (s : ℝ) := by
    rcases hy with rfl|rfl
    · exact ⟨1,by decide,by simp⟩
    · exact ⟨-1,by decide,by simp⟩
  have hH : (0 : ℝ) < H := Nat.cast_pos.mpr hh.1.1
  apply le_antisymm
  · obtain ⟨w,ha,he,hw⟩ := realize_polar hh.1 i hs
    have hm : direction w ∈ direction '' {v | inWindow (legClasses j) L T v} :=
      ⟨w,⟨ha,he.symm ▸ hl,he.symm ▸ hh.1.2.1⟩,rfl⟩
    refine (Metric.infEDist_le_edist_of_mem hm).trans ?_
    have eq := polar_chord x i s hx w
    rw [hw,he,Int.cast_one,mul_one] at eq
    rw [edist_dist,← eq,Real.sqrt_sq dist_nonneg]
  apply Metric.le_infEDist.mpr
  rintro _ ⟨w,hw,rfl⟩
  have hw' : inWindow (legClasses j) L T w := hw
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  refine Real.sqrt_le_iff.mpr ⟨dist_nonneg,?_⟩
  rw [polar_chord x i s hx w,div_le_div_iff₀ hH (ht_pos w)]
  have hd := deficit_positive hw'.1 i hs
  by_cases he : w.val 3 - s * w.val i.castSucc = 1
  · obtain ⟨k,hk,he'⟩ := deficit_one hw'.1 hw'.2.2 i hs he
    rw [he,he',Int.cast_one,mul_one]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hh.2 hk)) (by norm_num)
  have hz : (2 : ℝ) ≤ ((w.val 3 - s * w.val i.castSucc : ℤ) : ℝ) := by
    exact_mod_cast (show 2 ≤ w.val 3 - s * w.val i.castSucc by omega)
  linarith [mul_le_mul_of_nonneg_right hz hH.le,hw'.2.2]

theorem polar_distances (j : ℕ) (hj : 3 ≤ j) {ρ : ℝ} (hρ : ρ < 1) :
    ∀ᶠ T in (atTop : Filter ℝ), ∃ H : ℕ, IsGreatest (polarHeights j T) H ∧
      ∀ L ∈ Icc 0 (ρ*T), ∀ x ∈ poles,
        nearest (legClasses j) L T x = ENNReal.ofReal (Real.sqrt (2 / (H : ℝ))) := by
  filter_upwards [large_polar_heights hj hρ] with T h
  obtain ⟨H,hh,hl,ht⟩ := h
  exact ⟨H,hh,fun _ hL => polar_minimum hh (hL.2.trans hl) ht⟩

end SharpDistanceProfilesRationalPointsSpheres
