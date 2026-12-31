/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Lower
public import SharpDistanceProfilesRationalPointsSpheres.Profiles

/-!
# Bounding the model near a height-one center

At a distance just inside the first layer, the center's own
contribution is bounded by the prescribed offset. The separation
inequality forces any competing nonzero contribution to come from
a center of large height.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

theorem competing_scale {v w : primitive d} (hv : height v = 1) (hne : v ≠ w)
    (x : Sphere d) {R T a : ℝ} (hT : 0 < T) (ht : 2*R ≤ Real.sqrt T)
    (hx : dist x.val (direction v) ≤ a / Real.sqrt T)
    (hw : Real.sqrt (height w*T)*dist x.val (direction w) ≤ R) :
    T ≤ 2*a*Real.sqrt (height w*T) := by
  have hk := ht_pos w
  have hs := Real.sqrt_pos.mpr hT
  have hp : (1 : ℝ) ≤ pairing v w := by
    exact_mod_cast (show (1 : ℤ) ≤ pairing v w from positive_pairing hne)
  have he : Real.sqrt T ≤ Real.sqrt (height w*T)*dist (direction v) (direction w) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hT.le,Real.sq_sqrt (by positivity),chord_pairing,hv]
    field_simp
    linarith
  have hu := he.trans (mul_le_mul_of_nonneg_left
    (dist_triangle (direction v) x.val (direction w)) (Real.sqrt_nonneg _))
  rw [dist_comm (direction v),mul_add] at hu
  have h := mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg (height w*T))
  rw [← mul_div_assoc,le_div_iff₀ hs] at h
  have h' : Real.sqrt T ≤ 2*(Real.sqrt (height w*T)*dist x.val (direction v)) := by
    linarith
  have h'' := mul_le_mul_of_nonneg_right h' hs.le
  rw [← sq,Real.sq_sqrt hT.le] at h''
  linarith

theorem meridian_model (v : primitive d) (hv : height v = 1)
    {b : ℕ} (hb : b ∈ spectrum A v)
    {R T L C a : ℝ} (hT : 0 < T) (ht : 2*R ≤ Real.sqrt T)
    (hR : 0 ≤ R) (hL : L ∈ Icc 0 T) (ha : a = Real.sqrt (2*(b : ℝ)))
    (hC : 0 < C) (hC' : 2*a*R ≤ C)
    (hr : ∀ w, Ici R ⊆ radial (spectrum A w) (L/T))
    (hw : ∃ w, inWindow A L T w)
    (x : Sphere d) (hx : dist x.val (direction v) = (a*Real.sqrt T-C)/T) :
    model A L T x ≤ C/T := by
  apply (model_lower hL.1 hw x).2.1.2
  rintro _ ⟨w,rfl⟩
  have hs := Real.sqrt_pos.mpr hT
  have hk := Real.sqrt_pos.mpr (mul_pos (ht_pos w) hT)
  let r := Real.sqrt (height w*T)*dist x.val (direction w)
  change profile _ _ _ r / _ ≤ _
  by_cases he : v = w
  · subst w
    have hb' : a ∈ radial (spectrum A v) (L/T) := by
      refine ⟨b,hb,ha.ge,?_⟩
      by_cases hl : L = 0
      · exact Or.inl (by simp [hl])
      right
      rw [ha,le_div_iff₀ (Real.sqrt_pos.mpr (div_pos (lt_of_le_of_ne hL.1 (Ne.symm hl)) hT))]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
        (Real.sqrt_le_one.mpr ((div_le_one hT).mpr hL.2))
    have hm : a ∈ (if inWindow A L T v then insert 0 (radial (spectrum A v) (L/T))
        else radial (spectrum A v) (L/T)) := by
      split
      · exact mem_insert_of_mem _ hb'
      · exact hb'
    apply (div_le_div_of_nonneg_right (Metric.infDist_le_dist_of_mem hm) hk.le).trans
    dsimp only [r]
    rw [hv,one_mul,hx,Real.dist_eq,show Real.sqrt T * ((a*Real.sqrt T-C)/T)-a =
      -(C/Real.sqrt T) by field_simp; linear_combination (a*Real.sqrt T-C) * Real.sq_sqrt hT.le,
      abs_neg,abs_of_pos (by positivity)]
    exact le_of_eq (by field_simp; rw [Real.sq_sqrt hT.le])
  by_cases hh : R ≤ r
  · rw [profile_zero _ (hr w hh),zero_div]
    positivity
  have hu : dist x.val (direction v) ≤ a / Real.sqrt T := by
    rw [hx,div_le_div_iff₀ hT hs]
    nlinarith [mul_pos hC hs,congrArg (fun t => a*t) (Real.sq_sqrt hT.le)]
  have hu' := competing_scale hv he x hT ht hu (le_of_not_ge hh)
  have hr0 : 0 ≤ r := mul_nonneg hk.le dist_nonneg
  apply (div_le_div_of_nonneg_right (profile_bound (hr w) hR _ hr0) hk.le).trans
  rw [div_le_div_iff₀ hk hT]
  linarith only [mul_le_mul_of_nonneg_left hu' hR,mul_le_mul_of_nonneg_right hC' hk.le]

end SharpDistanceProfilesRationalPointsSpheres
