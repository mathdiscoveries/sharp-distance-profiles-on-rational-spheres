/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Closest
public import SharpDistanceProfilesRationalPointsSpheres.Meridian

/-!
# Lifting radial targets

On bounded scales the meridian error is at most a constant times the
inverse height cutoff. The upper estimate uses a point of the window
close to the resulting point on a pairing layer.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

theorem scaled_meridian (hd : 1 ≤ d) (v : primitive d) (x : Sphere d)
    {T F y r : ℝ} (hT : 0 < T) (hF : F^2 ≤ T)
    (hy : Real.sqrt (height v * T) * dist x.val (direction v) = y)
    (hyF : y ≤ F) (hr : r ∈ Icc 0 F) :
    ∃ z : Sphere d, Real.sqrt (height v * T) * dist z.val (direction v) = r ∧
      dist x.val z.val ≤ |y-r| / Real.sqrt (height v * T) + 2*F^2/T := by
  let s := Real.sqrt (height v * T)
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos (ht_pos v) hT)
  have hsq : T ≤ s^2 := by
    unfold s
    rw [Real.sq_sqrt (mul_pos (ht_pos v) hT).le]
    nlinarith [ht_one v]
  have hfs : F ≤ s := le_of_sq_le_sq (hF.trans hsq) hs.le
  have hy0 : 0 ≤ y := hy ▸ mul_nonneg hs.le dist_nonneg
  have ha : dist x.val (direction v) = y / s := (eq_div_iff hs.ne').mpr
    ((mul_comm _ s).trans hy)
  obtain ⟨z,hz,hxz⟩ := meridian_chord hd v x ha
    ((div_le_one hs).mpr (hyF.trans hfs)) (show r/s ∈ Icc (0 : ℝ) 1 from
      ⟨div_nonneg hr.1 hs.le,(div_le_one hs).mpr (hr.2.trans hfs)⟩)
  have hb (a : ℝ) (h : a ∈ Icc 0 F) : (a/s)^2 ≤ F^2/T := by
    rw [div_pow]
    exact div_le_div₀ (sq_nonneg _) ((sq_le_sq₀ h.1 (h.1.trans h.2)).mpr h.2)
      hT hsq
  refine ⟨z,?_,hxz.trans ?_⟩
  · change s * _ = _
    rw [hz,mul_div_cancel₀ _ hs.ne']
  · rw [← sub_div,abs_div,abs_of_pos hs]
    change |y-r|/s + _ + _ ≤ |y-r|/s + _
    rw [mul_div_assoc 2]
    linarith [hb y ⟨hy0,hyF⟩,hb r hr]

theorem nearest_le_point {L T : ℝ} (x : Sphere d) {w : primitive d}
    (hw : inWindow A L T w) :
    (nearest A L T x).toReal ≤ dist x.val (direction w) :=
  Metric.infDist_le_dist_of_mem (show direction w ∈ direction '' {u | inWindow A L T u}
    from ⟨w,hw,rfl⟩)

theorem lift_profile (hd : 1 ≤ d) (v : primitive d) (x : Sphere d)
    {L T F R C : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    (hF : F^2 ≤ T) (hr : Ici R ⊆ radial (spectrum A v) (L/T)) (hR : 0 ≤ R)
    (hyF : Real.sqrt (height v * T) * dist x.val (direction v) + R ≤ F)
    (hm : ∀ z : Sphere d, ∀ r ∈ radial (spectrum A v) (L/T), r ≤ F →
      Real.sqrt (height v * T) * dist z.val (direction v) = r →
      ∃ w, inWindow A L T w ∧ dist z.val (direction w) ≤ C/T) (hC : 0 ≤ C) :
    (nearest A L T x).toReal - model A L T x ≤ (C+2*F^2)/T := by
  let s := Real.sqrt (height v * T)
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos (ht_pos v) hT)
  let y := s * dist x.val (direction v)
  have hy : 0 ≤ y := mul_nonneg hs.le dist_nonneg
  change y + R ≤ F at hyF
  have hub (hw : ∃ w, inWindow A L T w) :
      profile (spectrum A v) (L/T) (inWindow A L T v) y / s ≤ model A L T x :=
    (model_lower hL hw x).2.1.1 (mem_range_self v)
  rcases closest_radius hr hR (inWindow A L T v) hy with ⟨hv,he⟩|⟨r,hmr,hry,he⟩
  · have h := hub ⟨v,hv⟩
    rw [he,show y = s * dist x.val (direction v) from rfl,mul_div_cancel_left₀ _ hs.ne'] at h
    exact (sub_nonpos.mpr ((nearest_le_point x hv).trans h)).trans (by positivity)
  obtain ⟨n,hn,hl,hu⟩ := hmr
  have hr0 := (Real.sqrt_nonneg _).trans hl
  obtain ⟨z,hz,hxz⟩ := scaled_meridian hd v x hT hF (show _ = y from rfl)
    (by linarith) (show r ∈ Icc 0 F from ⟨hr0,hry.trans hyF⟩)
  obtain ⟨w,hw,hzw⟩ := hm z r ⟨n,hn,hl,hu⟩ (hry.trans hyF) hz
  have h := hub ⟨w,hw⟩
  rw [he] at h
  have hn := (nearest_le_point x hw).trans (dist_triangle x.val z.val (direction w))
  rw [add_div]
  change dist x.val z.val ≤ |y-r| / s + _ at hxz
  linarith

end SharpDistanceProfilesRationalPointsSpheres
