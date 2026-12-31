/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.SharpPoint
public import SharpDistanceProfilesRationalPointsSpheres.HalfInteger
public import SharpDistanceProfilesRationalPointsSpheres.Directions

/-!
# Excluding nearby allowed directions at half-integral scales

Scale the displacement from the pole by the upper height. The squared
norm is bounded below by the least pairing after weighting by the
height fraction. Only its first coordinate can grow without bound if
the direction is close to the meridian test point.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

theorem scaled_projection (v w : primitive d) (hv : height v = 1)
    (hv0 : direction v 0 = 0) (T : ℝ) (hT : 0 < T)
    (y : Space d) (hy : y = T • (direction w - direction v)) :
    (w.val (0 : Fin (d+1)).castSucc : ℝ) = height w / T * y 0 ∧
    height w / T * ‖y‖^2 = 2 * (pairing v w : ℝ)*T := by
  have hk := ht_pos w
  subst y
  constructor
  · rw [PiLp.smul_apply,PiLp.sub_apply,hv0,sub_zero,smul_eq_mul]
    change _ = height w / T * (T * ((w.val (0 : Fin (d+1)).castSucc : ℝ) / height w))
    field_simp
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hT,← dist_eq_norm,dist_comm,mul_pow,
    chord_pairing,hv]
  field_simp

theorem meridian_exclusion (v : primitive d) (hv : height v = 1)
    (hv0 : direction v 0 = 0) {b : ℕ} (hb : IsLeast (spectrum A v) b)
    {C T s : ℝ} (hC : 0 < C) (hT : 0 < T) (hs : s^2 = 2*(b : ℝ)*T)
    (m : ℕ) (hm : s = (m : ℝ)+1/2) (hl : 8*(C+1+b)^2+1 ≤ s)
    (x : Sphere d) (hx : dist x.val (direction v) = (s-C)/T)
    (hc : ∃ c : ℝ, ‖x.val - direction v - c • EuclideanSpace.single 0 (1 : ℝ)‖ =
      ((s-C)/T)^2/2)
    (w : primitive d) (hw : allowed A w) (hk : height w ≤ T) :
    (C+1/8)/T ≤ dist x.val (direction w) := by
  have hs' : 2*C+1 ≤ s := by
    nlinarith [Nat.cast_nonneg (α := ℝ) b,sq_nonneg (C+(b : ℝ))]
  by_cases he : v = w
  · rw [← he,hx]
    exact div_le_div_of_nonneg_right (by linarith) hT.le
  have hn := positive_pairing he
  have hn' : ((pairing v w).toNat : ℤ) = pairing v w := Int.toNat_of_nonneg hn.le
  have hbw := hb.2 (show (pairing v w).toNat ∈ spectrum A v from ⟨by omega,w,hw,hn'.symm⟩)
  have hb' : (b : ℝ) ≤ (pairing v w : ℝ) := by rw [← hn']; exact_mod_cast hbw
  by_contra! h
  have hdist : T * ‖direction w - x.val‖ ≤ C+1/8 := by
    rw [← dist_eq_norm,dist_comm,mul_comm]
    exact ((lt_div_iff₀ hT).mp h).le
  let y := T • (direction w - direction v)
  have hy : ‖y‖ ≤ s+1/8 := by
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hT]
    have ht := norm_sub_le_norm_sub_add_norm_sub (direction w) x.val (direction v)
    rw [← dist_eq_norm x.val,hx] at ht
    have hh := mul_le_mul_of_nonneg_left ht hT.le
    rw [mul_add,mul_div_cancel₀ _ hT.ne'] at hh
    linarith
  obtain ⟨c,hc⟩ := hc
  have hy' : ‖y - (T*c) • EuclideanSpace.single 0 (1 : ℝ)‖ ≤ C+1+b := by
    have ht : T * (((s-C)/T)^2/2) ≤ (b : ℝ) := by
      field_simp
      nlinarith [mul_nonneg hC.le (show 0 ≤ s-C by linarith)]
    unfold y
    rw [mul_smul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hT,
      show direction w - direction v - c • EuclideanSpace.single 0 (1 : ℝ) =
        direction w - x.val + (x.val - direction v - c • EuclideanSpace.single 0 (1 : ℝ))
        by abel]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hT.le).trans
    rw [hc,mul_add]
    linarith
  obtain ⟨hu,hu'⟩ := scaled_projection v w hv hv0 T hT y rfl
  have hfrac : height w/T ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (ht_pos w).le hT.le,(div_le_one hT).mpr hk⟩
  apply half_integer_obstruction m _ hm hl hfrac hu
  · have hj : |y 0| ≤ ‖y‖ := by
      rw [← Real.norm_eq_abs]
      exact PiLp.norm_apply_le y 0
    exact hj.trans hy
  · calc
      s^2 ≤ height w/T * ‖y‖^2 := by rw [hs,hu']; gcongr
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hfrac.1
        linarith only [projection_error y (T*c),pow_le_pow_left₀ (norm_nonneg _) hy' 2]

end SharpDistanceProfilesRationalPointsSpheres
