/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Meridian

/-!
# Keeping a target away from both endpoints

Measure heights by their square roots. Move the target by at most
one rounding error so that the next rounding stays inside the window.
Control both the chord change and the quadratic error in the meridian
estimate using a common lower bound for the square roots of heights.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

theorem buffer_interval {l a k E H : ℝ} (hk : k ∈ Icc l a)
    (hE : 0 ≤ E) (hw : l+2*E ≤ a) (hh : H+2*E ≤ k) :
    ∃ p, |p-k| ≤ E ∧ H ≤ p ∧ ∀ q, |q-p| ≤ E → q ∈ Icc l a ∧ H ≤ q := by
  let p := min (a-E) (max (l+E) k)
  have hp : p ∈ Icc (l+E) (a-E) :=
    ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩
  have hpk : |p-k| ≤ E := by
    apply abs_le.mpr
    constructor
    · apply le_sub_iff_add_le.mpr
      exact le_min (by linarith [hk.2]) ((show -E+k ≤ k by linarith).trans (le_max_right _ _))
    · apply sub_le_iff_le_add.mpr
      exact (min_le_right _ _).trans (max_le (by linarith [hk.1]) (by linarith))
  refine ⟨p,hpk,by linarith [(abs_le.mp hpk).1],?_⟩
  intro q hq
  obtain ⟨hl,hu⟩ := abs_le.mp hq
  exact ⟨⟨by linarith [hp.1],by linarith [hp.2]⟩,by linarith [(abs_le.mp hpk).1]⟩

theorem chord_cost {a k s H F b : ℝ} (hs : 1 ≤ s) (hH : 0 < H)
    (hF : F ≤ H) (hk : H ≤ k) (ha : 0 ≤ a) (he : k*s*a = b) (hb : b ≤ F) :
    a ≤ 1 ∧ H^2*a^2 ≤ F^2 := by
  have hl : H*a ≤ F := calc
    _ ≤ k*s*a := mul_le_mul_of_nonneg_right
      (hk.trans (le_mul_of_one_le_right (hH.le.trans hk) hs)) ha
    _ ≤ F := he.le.trans hb
  exact ⟨le_of_mul_le_mul_left (by rw [mul_one]; exact hl.trans hF) hH,
    by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hl _⟩

theorem move_chord (hd : 1 ≤ d) (v : primitive d) (z : Sphere d)
    {k p s H F b D : ℝ} (hs : 1 ≤ s) (hH : 0 < H) (hF : F ≤ H)
    (hk : H ≤ k) (hp : H ≤ p) (hb : b ∈ Icc 0 F)
    (he : k*s*dist z.val (direction v) = b) (hdist : |p-k| ≤ D*s) :
    ∃ y : Sphere d, p*s*dist y.val (direction v) = b ∧
      H^2 * dist z.val y.val ≤ F*D + 2*F^2 := by
  let a := dist z.val (direction v)
  let a' := b/(p*s)
  have ha : 0 ≤ a := dist_nonneg
  have hs' : 0 < s := by linarith
  have hp' := hH.trans_le hp
  have ha' : 0 ≤ a' := div_nonneg hb.1 (by positivity)
  have he' : p*s*a' = b := mul_div_cancel₀ _ (by positivity)
  have hc := chord_cost hs hH hF hk ha he hb.2
  have hc' := chord_cost hs hH hF hp ha' he' hb.2
  have hu : H^2*|a-a'| ≤ F*D := by
    have ht : H^2 ≤ k*p := by rw [sq]; exact mul_le_mul hk hp hH.le (hH.le.trans hk)
    apply le_of_mul_le_mul_right _ hs'
    calc
      _ ≤ k*p * |a-a'| * s := by gcongr
      _ = b*|p-k| := by
        have hi : k*p*(a-a')*s = b*(p-k) := by
          change k*s*a = b at he
          linear_combination p*he - k*he'
        have hk' := hH.trans_le hk
        simpa only [abs_mul,abs_of_pos hk',abs_of_pos hp',abs_of_pos hs',
          abs_of_nonneg hb.1] using congrArg abs hi
      _ ≤ F*D*s := by
        rw [mul_assoc]
        exact mul_le_mul hb.2 hdist (abs_nonneg _) (hb.1.trans hb.2)
  obtain ⟨y,hy,hzy⟩ := meridian_chord hd v z (show dist z.val (direction v) = a from rfl)
    hc.1 (show a' ∈ Icc (0 : ℝ) 1 from ⟨ha',hc'.1⟩)
  refine ⟨y,by rw [hy,he'],?_⟩
  linarith only [mul_le_mul_of_nonneg_left hzy (sq_nonneg H),hc.2,hc'.2,hu]

end SharpDistanceProfilesRationalPointsSpheres
