/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Windows

/-!
# Separation of the contributing spherical caps

The positive integral pairing gives a lower bound for the chord between
distinct primitive directions. A cap containing a strict profile exceedance
has both radius and center height small enough for separation at large levels.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

/-- Use the other center's height cutoff to control each term of the triangle inequality. -/
theorem cross_cap {T t R : ℝ} (hT : 0 < T) (ht : 0 < t) (hR : 0 ≤ R)
    (hlarge : 2*R^2 ≤ t) (v w : primitive d) (x : Space d)
    (hx : Real.sqrt (height v*T) * dist x (direction v) < R)
    (hw : t * Real.sqrt (height w / T) < R) :
    Real.sqrt (height v) * Real.sqrt (height w) * dist x (direction v) < 1/2 := by
  have hv := ht_pos v
  have hw' := ht_pos w
  have hs := Real.sqrt_pos.mpr hT
  rw [Real.sqrt_mul hv.le] at hx
  rw [Real.sqrt_div hw'.le,← mul_div_assoc,div_lt_iff₀ hs] at hw
  have he := mul_lt_mul_of_pos_right hx (Real.sqrt_pos.mpr hw')
  have hf := mul_lt_mul_of_pos_left he ht
  have hg := mul_le_mul_of_nonneg_left hw.le hR
  have hu := mul_le_mul_of_nonneg_right hlarge hs.le
  apply lt_of_mul_lt_mul_right _ (mul_pos hs ht).le
  linarith

theorem separated_caps {T t R : ℝ} (hT : 0 < T) (ht : 0 < t) (hR : 0 ≤ R)
    (hlarge : 2*R^2 ≤ t) {v w : primitive d} (x : Space d)
    (hv : t * Real.sqrt (height v / T) < R)
    (hw : t * Real.sqrt (height w / T) < R)
    (hx : Real.sqrt (height v*T) * dist x (direction v) < R)
    (hy : Real.sqrt (height w*T) * dist x (direction w) < R) : v = w := by
  by_contra hne
  have h1 := cross_cap hT ht hR hlarge v w x hx hw
  have h2 := cross_cap hT ht hR hlarge w v x hy hv
  have h3 := mul_le_mul_of_nonneg_left (dist_triangle_left (direction v) (direction w) x)
    (mul_nonneg (Real.sqrt_nonneg (height v)) (Real.sqrt_nonneg (height w)))
  have ht1 : Real.sqrt (height v) * Real.sqrt (height w) * dist (direction v) (direction w) < 1 :=
    by linarith
  have h4 := pow_lt_pow_left₀ ht1 (by positivity) (show (2:ℕ) ≠ 0 by decide)
  rw [mul_pow,mul_pow,Real.sq_sqrt (ht_pos v).le,Real.sq_sqrt (ht_pos w).le,
    chord_pairing,mul_div_cancel₀ _ (mul_pos (ht_pos v) (ht_pos w)).ne',one_pow] at h4
  have h5 : (1:ℝ) ≤ pairing v w := by
    exact_mod_cast (show 1 ≤ pairing v w from positive_pairing hne)
  linarith

theorem event_support {B : Set ℕ} {β R s r : ℝ} (hr : Ici R ⊆ radial B β)
    (hR : 0 ≤ R) {e : Prop} (hs : 0 ≤ s) (hx : 0 ≤ r)
    (he : s < profile B β e r) : s < R ∧ r < R :=
  ⟨he.trans_le (profile_bound hr hR e hx),
    lt_of_not_ge fun h => he.not_ge ((profile_zero e (hr h)).le.trans hs)⟩

end SharpDistanceProfilesRationalPointsSpheres
