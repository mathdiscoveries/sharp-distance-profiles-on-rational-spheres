/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.DilationRecurrence

/-!
# Subtraction of the leading power

The power law has zero dilation difference. The ratio limit
determines its coefficient and ensures that the iterated remainder
tends to zero after geometric normalization.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology

theorem finite_part {m : ℝ → ℝ} {r a B C : ℝ}
    (hr : r ∈ Ioo (0:ℝ) 1) (ha : r * 4^a = 1) (hB : 0 < B)
    (hm : Tendsto (fun T : ℝ => m T / (T^a * B)) atTop (𝓝 1))
    (h : Tendsto (fun T => m T - r * m (4*T)) atTop (𝓝 C)) :
    Tendsto (fun T : ℝ => m T - T^a * B) atTop (𝓝 (C/(1-r))) := by
  apply dilation_recurrence hr
  · apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hT.le]
    linear_combination -T^a * B * ha
  intro T hT
  have he (n : ℕ) : r^n * ((4:ℝ)^n*T)^a = T^a := by
    rw [Real.mul_rpow (by positivity) hT.le,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 4),
      mul_comm (n:ℝ),Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 4),
      ← mul_assoc,← mul_pow,ha,one_pow,one_mul]
  have hu : Tendsto (fun n : ℕ => (4:ℝ)^n*T) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).atTop_mul_const hT
  have hx := ((hm.comp hu).sub_const 1).mul_const (T^a*B)
  rw [sub_self,zero_mul] at hx
  apply hx.congr'
  refine Eventually.of_forall fun n => ?_
  simp only [Function.comp_apply]
  conv_lhs => rhs; lhs; rw [← he n]
  have hpos : 0 < ((4:ℝ)^n*T)^a := by positivity
  field_simp

theorem dilation_factor {p : ℝ} (hp : (d:ℝ) < p) :
    2^d / (2:ℝ)^p ∈ Ioo (0:ℝ) 1 ∧
      2^d / (2:ℝ)^p * 4^((p-d)/2) = 1 := by
  constructor
  · exact ⟨by positivity,(div_lt_one (by positivity)).2 (by
      rw [← Real.rpow_natCast]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hp)⟩
  · have he : (4:ℝ)^((p-d)/2) = 2^p / (2:ℝ)^d := by
      rw [show (4:ℝ) = 2^(2:ℝ) by norm_num,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
        show 2*((p-d)/2) = p-d by ring,Real.rpow_sub (by norm_num : (0:ℝ) < 2),
        Real.rpow_natCast]
    rw [he]
    field_simp

end SharpDistanceProfilesRationalPointsSpheres
