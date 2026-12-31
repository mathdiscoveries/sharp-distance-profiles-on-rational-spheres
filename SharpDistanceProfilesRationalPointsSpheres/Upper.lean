/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Lift
public import SharpDistanceProfilesRationalPointsSpheres.Covering

/-!
# Uniform upper estimate from two approximation statements

The first input finds a primitive center of controlled height near the
observation point. The second approximates points of bounded scaled chord
on pairing layers by allowed directions in the window. Apply the second
input twice, first to ensure a coarse bound at larger center heights and
then with a larger radius cutoff to lift a closest target.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

private theorem coarse_lift (hd : 1 ≤ d) (v : primitive d) (x : Sphere d)
    {L T Y R C δ : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    (hF : R^2 ≤ T) (hR : 0 ≤ R) (hδ : 0 < δ) (hh : δ*T ≤ height v)
    (hy : Real.sqrt (height v * T) * dist x.val (direction v) ≤ Y)
    (hm : ∀ z : Sphere d, Real.sqrt (height v * T) * dist z.val (direction v) = R →
      ∃ w, inWindow A L T w ∧ dist z.val (direction w) ≤ C/T) :
    (nearest A L T x).toReal - model A L T x ≤ ((Y+R)/Real.sqrt δ+C)/T := by
  let s := Real.sqrt (height v * T)
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos (ht_pos v) hT)
  have hsq : s^2 = height v * T := Real.sq_sqrt (mul_pos (ht_pos v) hT).le
  have hrs : R ≤ s := le_of_sq_le_sq (hF.trans (by nlinarith [ht_one v])) hs.le
  obtain ⟨z,hz⟩ := chord_exists hd v (show R/s ∈ Icc (0 : ℝ) 2 from
    ⟨div_nonneg hR hs.le,((div_le_one hs).mpr hrs).trans (by norm_num)⟩)
  have he : s * dist z.val (direction v) = R := by rw [hz,mul_div_cancel₀ _ hs.ne']
  obtain ⟨w,hw,hzw⟩ := hm z he
  have hm0 : 0 ≤ model A L T x :=
    le_trans (div_nonneg Metric.infDist_nonneg hs.le)
      ((model_lower hL ⟨w,hw⟩ x).2.1.1 (mem_range_self v))
  have hst : Real.sqrt δ*T ≤ s := by
    apply le_of_sq_le_sq _ hs.le
    rw [mul_pow,Real.sq_sqrt hδ.le,hsq, sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh hT.le
  have hxz : dist x.val z.val ≤ (Y+R)/Real.sqrt δ/T := by
    apply (le_div_iff₀ hT).mpr
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hδ)).mpr
    rw [mul_assoc,mul_comm T]
    refine (mul_le_mul_of_nonneg_left hst dist_nonneg).trans ?_
    ·
      have ht := mul_le_mul_of_nonneg_left (dist_triangle_right x.val z.val (direction v)) hs.le
      change s * _ ≤ Y at hy
      nlinarith
  rw [add_div]
  have hn := (nearest_le_point x hw).trans (dist_triangle x.val z.val (direction w))
  linarith

theorem upper_reduction (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    (hf : (range (orbit (d := d) N)).Finite) {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1)
    (hc : ∃ D : ℝ, 0 < D ∧ ∀ᶠ X in (atTop : Filter ℝ), ∀ x : Sphere d,
      ∃ v : primitive d, height v ≤ X ∧
        Real.sqrt (height v * X) * dist x.val (direction v) ≤ D)
    (hl : ∀ F : ℝ, 0 ≤ F → ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ᶠ T in (atTop : Filter ℝ), ∀ L ∈ Icc 0 (ρ*T),
        ∀ v : primitive d, height v ≤ δ*T →
        ∀ z : Sphere d, ∀ r ∈ radial (spectrum A v) (L/T), r ≤ F →
          Real.sqrt (height v * T) * dist z.val (direction v) = r →
          ∃ w, inWindow A L T w ∧ dist z.val (direction w) ≤ C/T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in (atTop : Filter ℝ), ∀ L ∈ Icc 0 (ρ*T), ∀ x : Sphere d,
      (nearest A L T x).toReal - model A L T x ≤ C/T := by
  obtain ⟨D,hD,hc⟩ := hc
  obtain ⟨R,hR,hr⟩ := uniform_ray hd hN ha hf hρ
  obtain ⟨ε,B,hε,hB,hb⟩ := hl R hR
  let Y := D / Real.sqrt ε
  have hy : 0 < Y := by unfold Y; positivity
  obtain ⟨δ,C,hδ,hC,hm⟩ := hl (Y+R) (by positivity)
  have ht : Tendsto (fun T : ℝ => ε*T) atTop atTop :=
    tendsto_id.const_mul_atTop hε
  refine ⟨max ((Y+R)/Real.sqrt δ+B) (C+2*(Y+R)^2),lt_max_of_lt_right (by positivity),?_⟩
  filter_upwards [ht.eventually hc,hb,hm,eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (R^2),eventually_ge_atTop ((Y+R)^2)] with T ha₀ hb₀ hm₀ hT hRT hFT
  intro L hL x
  obtain ⟨v,hv,hx⟩ := ha₀ x
  have hxy : Real.sqrt (height v * T) * dist x.val (direction v) ≤ Y := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hε)).mpr
    rw [mul_right_comm,← Real.sqrt_mul (mul_pos (ht_pos v) hT).le,mul_assoc,mul_comm T]
    exact hx
  have hr₀ := hr v (L/T) ⟨div_nonneg hL.1 hT.le,(div_le_iff₀ hT).mpr hL.2⟩
  rcases le_total (height v) (δ*T) with h|h
  · refine (lift_profile hd v x hT hL.1 hFT hr₀ hR
      (add_le_add hxy le_rfl) (hm₀ L hL v h) hC.le).trans ?_
    exact div_le_div_of_nonneg_right (le_max_right _ _) hT.le
  · refine (coarse_lift hd v x hT hL.1 hRT hR hδ h hxy
      (fun z => hb₀ L hL v hv z R (hr₀ self_mem_Ici) le_rfl)).trans ?_
    exact div_le_div_of_nonneg_right (le_max_left _ _) hT.le

end SharpDistanceProfilesRationalPointsSpheres
