/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Peaks
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Meridians in chord coordinates

On a meridian through a fixed pole, replace the tangent projection of
a short chord by a tangent vector of the chord's length. The resulting
quadratic errors suffice at the profile scale.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1
open scoped InnerProductSpace

private theorem tangent_error {u t ξ : Space d} {a : ℝ}
    (hξ : ‖ξ‖ = 1) (ht : ‖t‖ = 1) (ha : ‖u‖ = a)
    {c : ℝ} (hc : 0 ≤ c) (hu : u = c • t - (a^2/2) • ξ) :
    ‖u - a • t‖ ≤ a^2 := by
  have he : ‖c • t - u‖ = a^2/2 := by
    rw [hu,sub_sub_cancel,norm_smul,hξ,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_one]
  have hb := abs_norm_sub_norm_le (c • t) u
  rw [he,ha,norm_smul,ht,mul_one,Real.norm_eq_abs,abs_of_nonneg hc] at hb
  have hl := norm_sub_le_norm_sub_add_norm_sub u (c • t) (a • t)
  rw [norm_sub_rev u (c • t),he,← sub_smul,norm_smul,ht,Real.norm_eq_abs] at hl
  linarith

private theorem chord_tangent {u ξ : Space d} (hξ : ‖ξ‖ = 1) (hx : ‖u + ξ‖ = 1)
    {a : ℝ} (ha : ‖u‖ = a) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∃ t : Space d, ‖t‖ = 1 ∧ ⟪t,ξ⟫_ℝ = 0 ∧ ‖u - a • t‖ ≤ a^2 := by
  have hi : ⟪u,ξ⟫_ℝ = -(a^2/2) := by
    have h := norm_add_sq_real u ξ
    rw [hx,hξ,ha] at h
    linarith
  let z := u + (a^2/2) • ξ
  have hz : z ≠ 0 := by
    intro he
    have hu := eq_neg_of_add_eq_zero_left he
    have h := congrArg norm hu
    rw [ha,norm_neg,norm_smul,hξ,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at h
    nlinarith
  let t := ‖z‖⁻¹ • z
  have ht : ‖t‖ = 1 := by
    rw [show t = ‖z‖⁻¹ • z from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  refine ⟨t,ht,?_,tangent_error hξ ht ha (norm_nonneg z) ?_⟩
  · unfold t z
    rw [real_inner_smul_left,inner_add_left,hi,real_inner_smul_self_left,hξ]
    ring
  · unfold t
    rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hz)]
    exact (add_sub_cancel_right _ _).symm

theorem meridian_chord (hd : 1 ≤ d) (v : primitive d) (x : Sphere d) {a b : ℝ}
    (ha : dist x.val (direction v) = a) (ha1 : a ≤ 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ∃ z : Sphere d, dist z.val (direction v) = b ∧
      dist x.val z.val ≤ |a-b| + a^2 + b^2 := by
  by_cases he : x.val = direction v
  · obtain ⟨z,hz⟩ := chord_exists hd v (show b ∈ Icc (0 : ℝ) 2 from
      ⟨hb.1,hb.2.trans (by norm_num)⟩)
    rw [he,dist_self] at ha
    refine ⟨z,hz,?_⟩
    rw [he,dist_comm,hz,← ha,zero_sub,abs_neg,abs_of_nonneg hb.1]
    nlinarith
  let ξ := direction v
  have hξ : ‖ξ‖ = 1 := by simpa [ξ,Metric.mem_sphere] using direction_sphere v
  have hx : ‖x.val - ξ + ξ‖ = 1 := by simp
  have ha0 := (dist_pos.mpr he).trans_eq ha
  rw [dist_eq_norm] at ha
  obtain ⟨t,ht,hi,hu⟩ := chord_tangent hξ hx ha ha0 ha1
  let c := Real.sqrt (b^2 - (b^2/2)^2)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c^2 = b^2 - (b^2/2)^2 := by
    have h : b^2 ≤ 1 := by nlinarith [hb.1,hb.2]
    exact Real.sq_sqrt (by nlinarith [sq_nonneg b])
  let w := c • t - (b^2/2) • ξ
  have hw : ‖w‖ = b := by
    apply (sq_eq_sq₀ (norm_nonneg _) hb.1).mp
    unfold w
    rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,hi,norm_smul,norm_smul,
      ht,hξ,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hc,abs_of_nonneg (by positivity)]
    linarith
  have hz : w + ξ ∈ Metric.sphere (0 : Space d) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_add_sq_real,hw,hξ,show ⟪w,ξ⟫_ℝ = -(b^2/2) by
      unfold w
      rw [inner_sub_left,real_inner_smul_left,hi,real_inner_smul_self_left,hξ]
      ring]
    ring
  refine ⟨⟨w+ξ,hz⟩,?_,?_⟩
  · change dist (w+ξ) ξ = b
    rw [dist_eq_norm,add_sub_cancel_right,hw]
  have hv := tangent_error hξ ht hw hc (show w = _ from rfl)
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (x.val - ξ) (a • t) w
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (a • t) (b • t) w
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,ht,norm_sub_rev (b • t)] at h₂
  change dist x.val (w+ξ) ≤ _
  rw [dist_eq_norm,add_comm w,← sub_sub]
  linarith


end SharpDistanceProfilesRationalPointsSpheres
