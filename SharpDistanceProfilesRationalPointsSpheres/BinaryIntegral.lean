/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.BinaryProfile
public import SharpDistanceProfilesRationalPointsSpheres.Plateau
public import SharpDistanceProfilesRationalPointsSpheres.RadialComparison
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Binary radial moments through the first transition

The pairing levels cover the ray from √2 throughout the closed plateau.
Splitting at half the first endpoint gives the two moment values according
to whether the center is present.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


theorem kappa_two : kappa 2 = 1 / 4 := by
  have h : 0 ≤ Real.pi * 4 / 3 := div_nonneg (mul_nonneg Real.pi_pos.le
    (by norm_num)) (by norm_num)
  change volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) /
    ((((2 : ℕ) : ℝ) + 1) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) = 1 / 4
  norm_num [measureReal_def, ENNReal.toReal_ofReal Real.pi_pos.le,
    ENNReal.toReal_ofReal h]
  rw [show 3 * (Real.pi * 4 / 3) = Real.pi * 4 by ring, ← div_div,
    div_self Real.pi_ne_zero]

theorem binary_ray {j : ℕ} (hj : 3 ≤ j) (v : primitive 2) {β : ℝ}
    (hβ : β ∈ Icc (0:ℝ) (1/2)) :
    radial (spectrum (legClasses j) v) β = Ici (Real.sqrt 2) := by
  have hr : radial (spectrum (legClasses j) v) β =
      radial (spectrum (legClasses j) v) 0 := by
    rcases hβ.1.eq_or_lt with he|he
    · rw [he]
    exact overlapping_intervals v (spectrum_infinite (by decide) (show 1 ≤ 2^j from one_le_pow₀ (by decide))
      (binary_nonempty j hj) v) he (fun _ hx => hβ.2.trans ((half_threshold j hj).2 hx))
  rw [hr]
  ext x
  constructor
  · rintro ⟨n,hn,hx,_⟩
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn.1)
    exact (Real.sqrt_le_sqrt (show (2:ℝ) ≤ 2*n by linarith)).trans hx
  · intro hx
    exact ⟨1,by simpa using square_successor hj v 0,by simpa using hx,Or.inl rfl⟩

private theorem segment (a b c : ℝ) :
    (∫ x in b..c, x * (a-x)^2) =
      (c^4/4 - 2*a*c^3/3 + a^2*c^2/2) - (b^4/4 - 2*a*b^3/3 + a^2*b^2/2) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => x^4/4 - 2*a*x^3/3 + a^2*x^2/2)
  · intro x _
    have h := hasDerivAt_id' x
    convert (((h.pow 4).div_const 4).sub
      (((h.pow 3).const_mul (2*a)).div_const 3)).add
      (((h.pow 2).const_mul (a^2)).div_const 2) using 1
    ring
  exact (show Continuous (fun x : ℝ => x * (a-x)^2) by fun_prop).intervalIntegrable _ _

private theorem ray_value {B : Set ℕ} {β a r : ℝ} (hr : radial B β = Ici a)
    (e : Prop) (hx : r ∈ Icc 0 a) :
    profile B β e r = if e ∧ r ≤ a/2 then r else a-r := by
  have ha : a ∈ (if e then insert (0:ℝ) (radial B β) else radial B β) := by
    rw [hr]
    split <;> simp
  unfold profile
  apply le_antisymm
  · by_cases he : e ∧ r ≤ a/2
    · rw [ite_eq_left he]
      have hz : (0:ℝ) ∈ (if e then insert 0 (radial B β) else radial B β) := by simp [he.1]
      simpa [Real.dist_eq,abs_of_nonneg hx.1] using
        (Metric.infDist_le_dist_of_mem (x := r) hz)
    · rw [ite_eq_right he]
      simpa [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hx.2)] using
        (Metric.infDist_le_dist_of_mem (x := r) ha)
  apply (Metric.le_infDist ⟨a,ha⟩).mpr
  intro y hy
  rw [Real.dist_eq]
  rw [hr] at hy
  split at hy
  · rename_i he
    rcases hy with rfl | hy
    · split <;> simp_all only [true_and, not_le] <;> linarith [le_abs_self (r-0)]
    · change a ≤ y at hy
      split
      · rename_i h
        linarith [neg_le_abs (r-y),h.2]
      linarith [neg_le_abs (r-y)]
  · rename_i he
    change a ≤ y at hy
    rw [ite_eq_right (by simp [he])]
    linarith [neg_le_abs (r-y)]

theorem binary_moment {j : ℕ} (hj : 3 ≤ j) (v : primitive 2) {β : ℝ}
    (hβ : β ∈ Icc (0:ℝ) (1/2)) (e : Prop) :
    radialMoment 2 (spectrum (legClasses j) v) β e 2 = if e then 1/12 else 1/6 := by
  let a := Real.sqrt 2
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha4 : a^4 = 4 := by
    rw [show 4 = 2*2 from rfl,pow_mul,show a^2 = 2 from Real.sq_sqrt (by norm_num)]
    norm_num
  let B := spectrum (legClasses j) v
  have hr : radial B β = Ici a := binary_ray hj v hβ
  let f := fun x => x * profile B β e x ^ 2
  have hc : Continuous f := continuous_id.mul ((profile_continuous B β e).pow 2)
  have hzero : ∀ x ∈ Ici (0:ℝ) \ Icc 0 a, f x = 0 := by
    intro x hx
    have hx' : x ∈ radial B β := by
      rw [hr]
      exact le_of_not_ge (fun h => hx.2 ⟨hx.1,h⟩)
    simp [f,profile_zero e hx']
  have h1 : (∫ x in (0:ℝ)..a/2, f x) =
      ∫ x in (0:ℝ)..a/2, x * ((if e then 0 else a)-x)^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith : 0 ≤ a/2)] at hx
    have h := hx.2
    unfold f
    rw [ray_value hr e ⟨hx.1,by linarith⟩]
    by_cases he : e <;> simp [he,h]
  have h2 : (∫ x in a/2..a, f x) = ∫ x in a/2..a, x * (a-x)^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith : a/2 ≤ a)] at hx
    have h := hx.1
    unfold f
    rw [ray_value hr e ⟨by linarith,hx.2⟩]
    split
    · rename_i he
      dsimp only
      rw [show a-x=x by linarith [he.2]]
    rfl
  unfold radialMoment
  norm_num only [Nat.cast_ofNat,kappa_two,Nat.reduceSub,pow_one,Real.rpow_two]
  change (1/2) * (∫ x in Ici (0:ℝ), f x) = _
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici
    (fun _ h => h.1) hzero,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ha,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (a/2))
      (hc.intervalIntegrable (a/2) a),h1,h2,segment,segment]
  split <;> ring_nf <;> rw [ha4] <;> norm_num

end SharpDistanceProfilesRationalPointsSpheres
