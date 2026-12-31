/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Slope
public import SharpDistanceProfilesRationalPointsSpheres.Slices

/-!
# Two inclusions for spherical superlevel sectors

Compare the truncated radial cone to axial cones at shifted levels.
For the inner inclusion the smaller axial cutoff keeps the Euclidean
norm below one after the slope has been bounded.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1
local notation "Plane" d:max => EuclideanSpace ℝ (Fin d)
open Metric
open scoped Pointwise

theorem normalize_axial {x : Space d} (hx : x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ y : Sphere d, x = c • y.val := by
  have hp := norm_pos_iff.mpr hx
  refine ⟨‖x‖,hp,⟨‖x‖⁻¹ • x,?_⟩,?_⟩
  · rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_cancel₀ hp.ne']
  · exact (smul_inv_smul₀ hp.ne' x).symm

variable {B : Set ℕ} {β R a b H t : ℝ} {e : Prop}
  {z : Space d} {F : Space d ≃ₗ[ℝ] (ℝ × Plane d)}
  (hf : F z = (1,0)) (hn : ∀ x, ‖x‖^2 = (F x).1 ^ 2 + ‖(F x).2‖ ^ 2)
  (hr : Ici R ⊆ radial B β) (ha : 0 < a) (hb : 0 < b) (hab : 1 ≤ a*b)
  (hR : R ≤ a) (ht : R^2 ≤ t)
include hf hn hr ha hb hab hR ht

theorem sector_upper :
    Ioo (0:ℝ) 1 • (Subtype.val '' {x : Sphere d | t*b < profile B β e (a * dist x.val z)}) ⊆
      F ⁻¹' {p | p.1 ∈ Ioo (0:ℝ) 1 ∧ (t-R^2)*b < profile B β e (a * ‖p.2‖ / p.1)} := by
  rintro _ ⟨c,hc,_,⟨x,hx,rfl⟩,rfl⟩
  change t*b < profile B β e (a * dist x.val z) at hx
  have ht0 := (sq_nonneg R).trans ht
  have hδ : a * dist x.val z ≤ R := le_of_not_gt fun h =>
    hx.not_ge ((profile_zero e (hr h.le)).le.trans (mul_nonneg ht0 hb.le))
  obtain ⟨hd,hw⟩ := axial_chord hf hn x
  obtain ⟨hu,he⟩ := slope_profile hd hw (norm_nonneg _) dist_nonneg ha hab hR hδ B β e
  have hu0 : 0 < (F x.val).1 := by linarith
  have hu1 : (F x.val).1 ≤ 1 := by nlinarith [sq_nonneg (dist x.val z)]
  change (F (c • x.val)).1 ∈ Ioo (0:ℝ) 1 ∧ (t-R^2)*b <
    profile B β e (a * ‖(F (c • x.val)).2‖ / (F (c • x.val)).1)
  simp only [map_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,norm_smul,Real.norm_eq_abs,
    abs_of_pos hc.1]
  refine ⟨⟨mul_pos hc.1 hu0,lt_of_le_of_lt (mul_le_of_le_one_right hc.1.le hu1) hc.2⟩,?_⟩
  rw [show a * (c * ‖(F x.val).2‖) / (c * (F x.val).1) =
    a * ‖(F x.val).2‖ / (F x.val).1 by have := hc.1; field_simp]
  linarith [(abs_le.mp he).1]

theorem sector_lower (hH : H ≤ 1 - (R/a)^2) :
    F ⁻¹' {p | p.1 ∈ Ioo (0:ℝ) H ∧ (t+R^2)*b < profile B β e (a * ‖p.2‖ / p.1)} ⊆
      Ioo (0:ℝ) 1 • (Subtype.val '' {x : Sphere d | t*b < profile B β e (a * dist x.val z)}) := by
  intro x hx
  have hx0 : x ≠ 0 := by
    intro h
    have hpos : 0 < (F x).1 := hx.1.1
    simp [h] at hpos
  obtain ⟨c,hc,y,rfl⟩ := normalize_axial hx0
  change (F (c • y.val)).1 ∈ Ioo (0:ℝ) H ∧ (t+R^2)*b <
    profile B β e (a * ‖(F (c • y.val)).2‖ / (F (c • y.val)).1) at hx
  simp only [map_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,norm_smul,Real.norm_eq_abs,
    abs_of_pos hc] at hx
  have hu : 0 < (F y.val).1 := pos_of_mul_pos_right hx.1.1 hc.le
  rw [show a * (c * ‖(F y.val).2‖) / (c * (F y.val).1) =
    a * ‖(F y.val).2‖ / (F y.val).1 by field_simp] at hx
  have ht0 := (sq_nonneg R).trans ht
  have hs : a * ‖(F y.val).2‖ / (F y.val).1 ≤ R := le_of_not_gt fun h =>
    hx.2.not_ge ((profile_zero e (hr h.le)).le.trans (by positivity))
  obtain ⟨hd,hw⟩ := axial_chord hf hn y
  have hδ : a * dist y.val z ≤ R := by
    rw [mul_div_assoc] at hs
    exact (mul_le_mul_of_nonneg_left (chord_le_slope hd hw hu (norm_nonneg _)) ha.le).trans hs
  obtain ⟨_,he⟩ := slope_profile hd hw (norm_nonneg _) dist_nonneg ha hab hR hδ B β e
  have hc1 : c < 1 := by
    have hsq := pow_le_pow_left₀ dist_nonneg ((le_div_iff₀ ha).mpr
      (show dist y.val z * a ≤ R by rwa [mul_comm])) 2
    have hle : H ≤ (F y.val).1 := by nlinarith [sq_nonneg (dist y.val z)]
    exact lt_of_mul_lt_mul_right (by simpa using hx.1.2.trans_le hle :
      c * (F y.val).1 < 1 * (F y.val).1) hu.le
  refine ⟨c,⟨hc,hc1⟩,_,⟨y,?_,rfl⟩,rfl⟩
  change t*b < profile B β e (a * dist y.val z)
  linarith [hx.2,(abs_le.mp he).2]

end SharpDistanceProfilesRationalPointsSpheres
