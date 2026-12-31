/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.RemoveDilations
public import SharpDistanceProfilesRationalPointsSpheres.GaussianMass

/-!
# Inverting the Gaussian scale average

Separate the four unit factors. The remaining weights have total mass
strictly less than four, so a bounded error can be recovered from its
averages at the Gaussian scales.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology
local notation "GZ" => GaussianInt

local notation "NZ" => {a : GZ // a ≠ 0}

theorem unit_mass : HasSum (fun a : NZ => if a.val.norm = 1 then (1:ℝ) else 0) 4 := by
  let u (a : GZ) : ℝ := if a.norm = 1 then 1 else 0
  have H : HasSum u (∑ a ∈ normShell 1, u a) := by
    refine hasSum_sum_of_ne_finset_zero fun a ha => ?_
    simp [u,show a.norm ≠ 1 from fun e => ha (mem_normShell.mpr (by simpa using e))]
  have he : (∑ a ∈ normShell 1, u a) = (∑ _a ∈ normShell 1, (1:ℝ)) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    simp [u,mem_normShell.mp ha]
  rw [he,Finset.sum_const,first_shell] at H
  refine (Subtype.coe_injective.hasSum_iff (f := u) ?_).mpr (by simpa using H)
  intro z hz
  have h : z = 0 := by by_contra h; exact hz ⟨⟨z,h⟩,rfl⟩
  simp [u,h]

theorem undo_gaussian {f : ℝ → ℝ} {C : ℝ} (hf : ∀ T, 0 < T → |f T| ≤ C)
    (he : Tendsto (fun T => ∑' a : NZ, ((a.val.norm:ℝ)^2)⁻¹ * f (T / a.val.norm))
      atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  let U (a : NZ) : ℝ := if a.val.norm = 1 then 1 else 0
  let b (a : NZ) : ℝ := a.val.norm
  let w (a : NZ) := (b a ^ 2)⁻¹ - U a
  have hb (a : NZ) : 0 < b a := Int.cast_pos.mpr (GaussianInt.norm_pos.mpr a.property)
  have hn (a : NZ) : 0 ≤ w a := by
    unfold w U
    split
    · rename_i h
      simp only [b,h,Int.cast_one,one_pow,inv_one,sub_self,le_refl]
    rw [sub_zero]; positivity
  refine remove_dilations (w := w) (gaussian_series.sub unit_mass) hn hb
    (a := 4) (by linarith [gaussian_mass_bound]) hf (he.congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  have H : Summable (fun a : NZ => ((a.val.norm:ℝ)^2)⁻¹ * f (T / a.val.norm)) := by
    apply Summable.of_norm_bounded (gaussian_series.summable.mul_right C)
    intro a
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((a.val.norm:ℝ)^2)⁻¹)]
    exact mul_le_mul_of_nonneg_left (hf _ (div_pos hT (hb a))) (by positivity)
  have h (a : NZ) : w a * f (T / b a) = (b a ^ 2)⁻¹ * f (T / b a) - U a * f T := by
    unfold w U
    rw [sub_mul]
    split
    · rename_i ha
      simp only [b,ha,Int.cast_one,div_one]
    simp
  simp_rw [h]
  change _ = 4 * f T + ∑' a : NZ, (((a.val.norm:ℝ)^2)⁻¹ * f (T / a.val.norm) - U a * f T)
  have ht : HasSum U 4 := unit_mass
  rw [H.tsum_sub (ht.summable.mul_right _),(ht.mul_right _).tsum_eq]
  ring

end SharpDistanceProfilesRationalPointsSpheres
