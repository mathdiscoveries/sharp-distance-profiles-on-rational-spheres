/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.TailCompare
public import SharpDistanceProfilesRationalPointsSpheres.TailShift

/-!
# Errors in the high tail regime

The cutoff at height one makes the axial truncation loss at most of
relative order 1/t. The two shifts cost the same order by the stability
bound for the profile sum.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

variable {R L T t C B D : ℝ}

theorem truncation_loss (hT : 0 < T) (hT' : R^2 ≤ T) (hR : 0 ≤ R)
    (ht : 1 ≤ t) (hB : 0 < B)
    (hb : ∀ s : ℝ, 0 ≤ s → tailSum A L T s ≤ B / (max 1 s)^d)
    (hr : ∀ v, Ici R ⊆ radial (spectrum A v) (L/T)) :
    (1-(1-R^2/T)^(d+1)) * tailSum A L T (t+R^2) ≤
      ((d:ℝ)+1)*R^2*B / t^(d+1) := by
  have ht0 := zero_lt_one.trans_le ht
  by_cases h : R * Real.sqrt T ≤ t
  · rw [tail_sum_zero hT hR (h.trans (le_add_of_nonneg_right (sq_nonneg R))) hr,mul_zero]
    positivity
  have hle : t ≤ T := by
    have hR' := Real.sqrt_le_sqrt hT'
    rw [Real.sqrt_sq hR] at hR'
    apply (le_of_not_ge h).trans
    simpa [← sq,Real.sq_sqrt hT.le] using mul_le_mul_of_nonneg_right hR' (Real.sqrt_nonneg T)
  have hl : 1-(1-R^2/T)^(d+1) ≤ ((d:ℝ)+1) * R^2 / t := by
    have hu := (div_le_one hT).mpr hT'
    have hh := one_add_mul_le_pow (show -2 ≤ -(R^2/T) by linarith) (d+1)
    rw [Nat.cast_add,Nat.cast_one,← sub_eq_add_neg] at hh
    apply le_trans _ (div_le_div_of_nonneg_left (by positivity) ht0 hle)
    rw [mul_div_assoc]
    linarith
  have hs : tailSum A L T (t+R^2) ≤ B / t^d :=
    (hb _ (by positivity)).trans (div_le_div_of_nonneg_left hB.le (by positivity)
      (pow_le_pow_left₀ ht0.le ((le_add_of_nonneg_right (sq_nonneg R)).trans (le_max_right _ _)) _))
  refine (mul_le_mul hl hs (tail_sum_nonneg _ _ _ hT) (by positivity)).trans_eq ?_
  rw [pow_succ t]
  field_simp

theorem large_tail_error (hd : 1 ≤ d) (hT : 0 < T) (hT' : R^2 ≤ T) (hR : 0 ≤ R)
    (ht : 1 ≤ t) (hC : 0 < C) (hB : 0 < B) (hD : 0 ≤ D)
    (ht' : 2*(C+R+R^2+1) ≤ t)
    (hL : 0 ≤ L) (hw : ∃ w, inWindow A L T w)
    (hr : ∀ v, Ici R ⊆ radial (spectrum A v) (L/T))
    (he : ∀ x, nearest A L T x < ∞ ∧ 0 ≤ (nearest A L T x).toReal - model A L T x ∧
      (nearest A L T x).toReal - model A L T x ≤ C/T)
    (hb : ∀ s : ℝ, 0 ≤ s → tailSum A L T s ≤ B / (max 1 s)^d)
    (hs : ∀ s u : ℝ, 0 < s → s ≤ u →
      tailSum A L T s - tailSum A L T u ≤ D * (u-s) / s^(d+1)) :
    |tail A L T t - tailSum A L T t| ≤
      (D * (C+R^2) * 2^(d+1) + D*R^2 + ((d:ℝ)+1)*R^2*B) / t^(d+1) := by
  have ht0 := zero_lt_one.trans_le ht
  obtain ⟨hl,hu⟩ := tail_bracket hT ht0.le he
  have hx := (model_bracket hd hT hT' ht0 hR (by nlinarith) (by linarith) hL hw hr).1.trans hl
  have hy := hu.trans (model_bracket hd hT hT' (t := t-C) (by nlinarith) hR
    (by nlinarith) (by linarith) hL hw hr).2
  rw [add_div,add_div,abs_le]
  constructor
  · have h1 := hs t (t+R^2) ht0 (by nlinarith)
    rw [add_sub_cancel_left] at h1
    have h2 := truncation_loss hT hT' hR ht hB hb hr
    have h3 : 0 ≤ D * (C+R^2) * 2^(d+1) / t^(d+1) := by positivity
    linarith only [hx,h1,h2,h3]
  · apply (sub_le_sub hy (le_refl (tailSum A L T t))).trans
    have h1 := hs (t-C-R^2) t (by nlinarith) (by nlinarith)
    rw [show t-(t-C-R^2) = C+R^2 by ring] at h1
    have h2 : D * (C+R^2) / (t-C-R^2)^(d+1) ≤ D * (C+R^2) * 2^(d+1) / t^(d+1) := by
      apply le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity : 0 ≤ t/2) (by linarith : t/2 ≤ t-C-R^2) (d+1)))
      rw [div_pow,div_div_eq_mul_div]
    have h3 : 0 ≤ D*R^2 / t^(d+1) := by positivity
    have h4 : 0 ≤ ((d:ℝ)+1)*R^2*B / t^(d+1) := by positivity
    linarith only [h1,h2,h3,h4]

end SharpDistanceProfilesRationalPointsSpheres
