/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Rescale
public import SharpDistanceProfilesRationalPointsSpheres.Signal

/-!
# Integrated error above the critical exponent

The levelwise remainder has an extra factor of the inverse square root
of the ceiling at each fixed positive rescaled level. Near zero the
coarser decay of the two tails provides an integrable majorant.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology

theorem scaled_error_zero {α p C u : ℝ} (hu : 0 < u)
    (he : ∀ᶠ T in (atTop : Filter ℝ), ∀ t : ℝ, 1 ≤ t →
      |tail A (α*T) T t - tailSum A (α*T) T t| ≤ C / t ^ (d+1)) :
    Tendsto (fun T : ℝ => Real.sqrt T ^ d * tail A (α*T) T (Real.sqrt T * u ^ p⁻¹) -
      Real.sqrt T ^ d * tailSum A (α*T) T (Real.sqrt T * u ^ p⁻¹)) atTop (𝓝 0) := by
  have hv := Real.rpow_pos_of_pos hu p⁻¹
  have hs := Real.tendsto_sqrt_atTop
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop
    (hs.atTop_mul_const (pow_pos hv (d+1))) (a := C))
  filter_upwards [he,hs.eventually (eventually_ge_atTop (1/u^p⁻¹)),eventually_gt_atTop 0]
    with T h ht hT
  have h1 := Real.sqrt_pos.mpr hT
  rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos h1 d)]
  refine le_trans (mul_le_mul_of_nonneg_left (h _ ((div_le_iff₀ hv).mp ht))
    (pow_pos h1 d).le) ?_
  rw [mul_pow,pow_succ (Real.sqrt T)]
  exact le_of_eq (by field_simp)

theorem scaled_majorant {p B K : ℝ} (hp : (d:ℝ) < p) (hK : 0 < K) :
    IntegrableOn ((Iio (K^p)).indicator (fun u : ℝ => B / (u ^ p⁻¹)^d)) (Ioi 0) := by
  have hp0 := lt_of_le_of_lt (Nat.cast_nonneg d) hp
  have hp' : -1 < -(p⁻¹ * (d:ℝ)) := by
    rw [neg_lt_neg_iff,inv_mul_eq_div,div_lt_iff₀ hp0,one_mul]
    exact hp
  rw [IntegrableOn,integrable_indicator_iff measurableSet_Iio,IntegrableOn,
    Measure.restrict_restrict measurableSet_Iio,inter_comm,Ioi_inter_Iio]
  refine (((intervalIntegral.integrableOn_Ioo_rpow_iff (Real.rpow_pos_of_pos hK p)).mpr hp').const_mul B).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have h := (mem_Ioo.mp hu).1.le
  rw [Real.rpow_neg h,Real.rpow_mul_natCast h,div_eq_mul_inv]

end SharpDistanceProfilesRationalPointsSpheres
