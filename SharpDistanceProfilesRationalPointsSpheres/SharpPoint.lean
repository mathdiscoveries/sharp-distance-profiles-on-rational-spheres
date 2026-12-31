/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Meridian

/-!
# The test point for sharpness

Choose a height-one pole perpendicular to the first coordinate and
move on the meridian spanned by that coordinate and the pole. The
component of the displacement along the pole is quadratic in the chord.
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

theorem transverse_pole (hd : 1 ≤ d) :
    ∃ v : primitive d, height v = 1 ∧ direction v 0 = 0 := by
  let z : Fin (d+2) → ℤ := Fin.snoc (α := fun _ => ℤ)
    (fun i => if i = Fin.last d then 1 else 0) 1
  have hl : z (Fin.last (d+1)) = 1 := by simp [z]
  have h : z ∈ primitive d := by
    refine ⟨by rw [hl]; decide,?_,?_⟩
    · simp [z,ite_pow]
    intro n hn
    have hu := hn (Fin.last (d+1))
    rw [hl] at hu
    exact Nat.eq_one_of_dvd_one (by exact_mod_cast hu)
  have hn : (0 : Fin (d+1)) ≠ Fin.last d := by
    intro he
    have := congrArg Fin.val he
    simp at this
    omega
  exact ⟨⟨z,h⟩,by simp [height,hl],by simp [direction,z,hn]⟩

theorem first_meridian (v : primitive d) (hv : direction v 0 = 0)
    {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    ∃ x : Sphere d, dist x.val (direction v) = b ∧
      ∃ c : ℝ, ‖x.val - direction v - c • EuclideanSpace.single 0 (1 : ℝ)‖ = b^2/2 := by
  let ξ := direction v
  let t : Space d := EuclideanSpace.single 0 1
  have hξ : ‖ξ‖ = 1 := by simpa [ξ,Metric.mem_sphere] using direction_sphere v
  have ht : ‖t‖ = 1 := by simp [t,EuclideanSpace.single]
  have hi : ⟪t,ξ⟫_ℝ = 0 := by simp [t,ξ,EuclideanSpace.inner_single_left,hv]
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
  refine ⟨⟨w+ξ,hz⟩,?_,c,?_⟩
  · change dist (w+ξ) ξ = b
    rw [dist_eq_norm,add_sub_cancel_right,hw]
  change ‖w+ξ-ξ-c • t‖ = _
  rw [add_sub_cancel_right,show w = c • t - (b^2/2) • ξ from rfl,sub_right_comm,sub_self,zero_sub,norm_neg,
    norm_smul,hξ,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_one]

theorem projection_error (y : Space d) (c : ℝ) :
    ‖y‖^2 - (y 0)^2 ≤ ‖y - c • EuclideanSpace.single 0 (1 : ℝ)‖^2 := by
  rw [norm_sub_sq_real,real_inner_smul_right,EuclideanSpace.inner_single_right,norm_smul]
  simp only [EuclideanSpace.single,PiLp.norm_single,Real.norm_eq_abs,abs_one,mul_one,
    sq_abs,starRingEnd_apply,star_trivial,one_mul]
  nlinarith [sq_nonneg (c-y 0)]

end SharpDistanceProfilesRationalPointsSpheres
