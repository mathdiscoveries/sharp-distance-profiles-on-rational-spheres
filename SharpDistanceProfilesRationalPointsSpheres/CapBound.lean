/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Cone

/-!
# A uniform upper bound on chordal cap probability

Split the Euclidean sector into a smaller homothetic sector and a
shell contained in a ball. This upper estimate suffices for decay of
strict tails and requires no formula for the chord density.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1
open Metric
open scoped Pointwise

theorem sector_inclusion (z : Space d) {r : ℝ}
    (E : Set (Sphere d)) (hE : ∀ x ∈ E, dist x.val z < r) :
    let S := Ioo (0 : ℝ) 1 • (Subtype.val '' E)
    S ⊆ (1-r) • S ∪ ball z (2*r) := by
  intro S
  rintro _ ⟨a,ha,_,⟨x,hx,rfl⟩,rfl⟩
  by_cases h : a < 1-r
  · have hp := ha.1.trans h
    left
    refine ⟨(a/(1-r)) • x.val,?_,?_⟩
    · exact ⟨_,⟨div_pos ha.1 hp,(div_lt_one hp).mpr h⟩,_,⟨x,hx,rfl⟩,rfl⟩
    · change (1-r) • ((a/(1-r)) • x.val) = a • x.val
      rw [smul_smul,mul_div_cancel₀ _ hp.ne']
  right
  apply mem_ball.mpr
  have hnorm : ‖x.val‖ = 1 := by simp
  have he : dist (a • x.val) x.val = 1-a := by
    rw [dist_eq_norm,show a • x.val - x.val = (a-1) • x.val by rw [sub_smul,one_smul],norm_smul,hnorm,mul_one,Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr ha.2)]
    ring
  linarith [dist_triangle (a • x.val) x.val z,hE x hx]

theorem sector_bound (z : Space d) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (E : Set (Sphere d)) (hE : ∀ x ∈ E, dist x.val z < r) :
    volume.real (Ioo (0 : ℝ) 1 • (Subtype.val '' E)) ≤
      2^(d+1) * r^d * volume.real (ball (0 : Space d) 1) := by
  let S := Ioo (0 : ℝ) 1 • (Subtype.val '' E)
  have hf : volume S ≠ ∞ := by
    refine (lt_of_le_of_lt (measure_mono (show S ⊆ ball (0 : Space d) 1 from ?_))
      measure_ball_lt_top).ne
    rintro _ ⟨a,ha,_,⟨x,_,rfl⟩,rfl⟩
    have hnorm : ‖x.val‖ = 1 := by simp
    rw [mem_ball,dist_zero_right,norm_smul,hnorm,Real.norm_eq_abs,abs_of_pos ha.1,mul_one]
    exact ha.2
  have h := (measure_mono (μ := volume) (sector_inclusion z E hE)).trans (measure_union_le _ _)
  have h0 : 0 ≤ 1-r := by linarith
  rw [Measure.addHaar_smul_of_nonneg volume h0,finrank_euclideanSpace_fin] at h
  have hp : ENNReal.ofReal ((1-r)^(d+1)) * volume S ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
  have hb := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hp,measure_ball_lt_top.ne⟩) h
  rw [ENNReal.toReal_add hp measure_ball_lt_top.ne,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),Measure.addHaar_ball_of_pos volume z
      (by positivity : 0 < 2*r),ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
      finrank_euclideanSpace_fin,mul_pow,pow_succ r] at hb
  have hl : (1-r)^(d+1) ≤ 1-r := pow_le_of_le_one h0 (by linarith) (by omega)
  apply le_of_mul_le_mul_left _ hr
  simp only [measureReal_def]
  linarith only [hb,mul_le_mul_of_nonneg_right hl (show 0 ≤ (volume S).toReal from ENNReal.toReal_nonneg)]

theorem sigma_cap (z : Space d) {r : ℝ} (hr : 0 < r) :
    (sigma d).real {x | dist x.val z < r} ≤ 2^(d+1)*r^d := by
  let := sigma_probability d
  by_cases h : r ≤ 1
  · let E : Set (Sphere d) := {x | dist x.val z < r}
    have hm : MeasurableSet E :=
      (continuous_subtype_val.dist continuous_const).measurable measurableSet_Iio
    have hb := sector_bound z hr h E (fun _ hx => hx)
    have hv : 0 < volume.real (ball (0 : Space d) 1) :=
      ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
    change (sigma d).real E ≤ _
    unfold sigma
    simp only [measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_inv,Measure.toSphere_apply' _ hm,Measure.toSphere_apply_univ,
      finrank_euclideanSpace_fin,ENNReal.toReal_natCast]
    simp only [measureReal_def] at hv hb
    rw [inv_mul_le_iff₀ (by positivity)]

    exact (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans_eq (by ring)
  exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ (le_of_not_ge h)))

end SharpDistanceProfilesRationalPointsSpheres
