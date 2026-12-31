/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Exclusion
public import SharpDistanceProfilesRationalPointsSpheres.Competitors
public import SharpDistanceProfilesRationalPointsSpheres.Uniform
public import SharpDistanceProfilesRationalPointsSpheres.FiniteOrbits
public import SharpDistanceProfilesRationalPointsSpheres.Windows

/-!
# Sharpness of the uniform error

At arbitrarily large upper endpoints one meridian test point works
simultaneously for every lower endpoint in the prescribed range.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

theorem half_scales {a : ℝ} (ha : 0 < a) (R C B X : ℝ) :
    ∃ T : ℝ, X ≤ T ∧ 0 < T ∧ 2*R ≤ Real.sqrt T ∧
      (a*Real.sqrt T-C)/T ∈ Icc (0 : ℝ) 1 ∧
      B ≤ a*Real.sqrt T ∧ ∃ m : ℕ, a*Real.sqrt T = (m : ℝ)+1/2 := by
  let H := max (Real.sqrt X) (max (2*R) (a+|C|+1))
  obtain ⟨m,hm⟩ := exists_nat_gt (max B (max C (a*H)))
  obtain ⟨hb,hc,hh⟩ := (max_lt_iff.mp hm).imp_right max_lt_iff.mp
  let u := ((m : ℝ)+1/2)/a
  have hu : 0 < u := by unfold u; positivity
  have he : a*u = (m : ℝ)+1/2 := mul_div_cancel₀ _ ha.ne'
  have hl : H ≤ u := (mul_le_mul_iff_right₀ ha).mp (by linarith)
  obtain ⟨hx,hr,hl'⟩ := (max_le_iff.mp hl).imp_right max_le_iff.mp
  refine ⟨u^2,(Real.sqrt_le_iff.mp hx).2,by positivity,?_⟩
  rw [Real.sqrt_sq hu.le]
  refine ⟨hr,⟨div_nonneg (by linarith) (sq_nonneg _),?_⟩,by linarith,m,he⟩
  apply (div_le_one (by positivity)).mpr
  nlinarith [neg_le_abs C, abs_nonneg C]

theorem simultaneous_sharpness (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) (X : ℝ) :
    ∃ T : ℝ, X ≤ T ∧ 0 < T ∧ ∃ x : Sphere d, ∀ L ∈ Icc 0 (ρ*T),
      (1/8)/T ≤ (nearest A L T x).toReal - model A L T x := by
  obtain ⟨v,hv,hv0⟩ := transverse_pole hd
  have hne := (spectrum_infinite hd hN ha v).nonempty
  let b := Nat.find hne
  have hb : IsLeast (spectrum A v) b := ⟨Nat.find_spec hne,fun _ => Nat.find_min' hne⟩
  let a := Real.sqrt (2*(b : ℝ))
  have hb0 : 0 < b := hb.1.1
  have ha0 : 0 < a := by unfold a; positivity
  obtain ⟨R,hR,hr⟩ := uniform_ray hd hN ha (finite_orbits d hN) hρ
  let C := 2*a*R+1
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨Y,hY⟩ := eventually_atTop.1 (windows_nonempty hd hN ha hρ)
  obtain ⟨T,hxy,hT,ht,hc,hl,m,hm⟩ :=
    half_scales ha0 R C (8*(C+1+b)^2+1) (max X Y)
  obtain ⟨x,hx,hx'⟩ := first_meridian v hv0 hc
  refine ⟨T,(max_le_iff.mp hxy).1,hT,x,?_⟩
  intro L hL
  have hw := (hY T (max_le_iff.mp hxy).2).2 L hL.2
  have he : (a*Real.sqrt T)^2 = 2*(b : ℝ)*T := by
    unfold a
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hT.le]
  have hn : ENNReal.ofReal ((C+1/8)/T) ≤ nearest A L T x := by
    apply Metric.le_infEDist.mpr
    rintro _ ⟨w,hw',rfl⟩
    rw [edist_dist]
    have hh : inWindow A L T w := hw'
    exact ENNReal.ofReal_le_ofReal
      (meridian_exclusion v hv hv0 hb hC hT he m hm hl x hx hx' w hh.1 hh.2.2)
  have hu := ENNReal.toReal_mono (model_lower hL.1 hw x).1.ne hn
  rw [ENNReal.toReal_ofReal (by positivity),add_div] at hu
  have hL' : L ∈ Icc 0 T :=
    ⟨hL.1,hL.2.trans (mul_le_of_le_one_left hT.le hρ.2.le)⟩
  have hmodel := meridian_model v hv hb.1 hT ht hR hL' (show a = _ from rfl) hC
    (by unfold C; linarith) (fun w => hr w _ ⟨div_nonneg hL.1 hT.le,
      (div_le_iff₀ hT).mpr hL.2⟩) hw x hx
  linarith

theorem profile_sharpness (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    ∀ α ∈ Icc 0 ρ, ∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, ∃ T : ℝ, X ≤ T ∧ 0 < T ∧
      ∃ x : Sphere d, c/T ≤ (nearest A (α*T) T x).toReal - model A (α*T) T x := by
  intro α hα
  refine ⟨1/8,by norm_num,fun X => ?_⟩
  obtain ⟨T,hx,ht,x,h⟩ := simultaneous_sharpness hd hN ha hρ X
  exact ⟨T,hx,ht,x,h _ ⟨mul_nonneg hα.1 ht.le,mul_le_mul_of_nonneg_right hα.2 ht.le⟩⟩

end SharpDistanceProfilesRationalPointsSpheres
