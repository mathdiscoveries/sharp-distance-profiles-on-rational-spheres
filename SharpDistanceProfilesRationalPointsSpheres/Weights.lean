/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.HeightSeries
public import SharpDistanceProfilesRationalPointsSpheres.Peaks
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Supercritical coefficients

A positive profile value at radius one half supplies a positive radial
moment. Finitely many spectra suffice for a uniform majorant of the weights.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory Metric
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


theorem kappa_pos (d : ℕ) : 0 < kappa d := by
  have hv (n : ℕ) : 0 < volume.real
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne
  exact div_pos (hv d) (mul_pos (by positivity) (hv (d+1)))

theorem radialMoment_pos (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {α p : ℝ} (hα : α ∈ Ico (0:ℝ) 1) (hp : 0 < p) (v : primitive d) (e : Prop) :
    0 < radialMoment d (spectrum A v) α e p := by
  obtain ⟨R,_,hr⟩ := radial_ray hd hN ha v hα
  have h := hr α ⟨hα.1,le_rfl⟩
  let f := fun r : ℝ => r ^ (d-1) * profile (spectrum A v) α e r ^ p
  have hc : Continuous f := (continuous_id.pow (d-1)).mul
    ((profile_continuous _ _ _).rpow_const (fun _ => Or.inr hp.le))
  have hn : 0 ≤ᵐ[volume.restrict (Ici (0:ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    exact mul_nonneg (pow_nonneg (mem_Ici.mp hx) _) (Real.rpow_nonneg Metric.infDist_nonneg _)
  have hhalf : 0 < f (1/2) := mul_pos (by positivity)
    (Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) (profile_half v h e)) _)
  have ho : IsOpen ({x | 0 < f x} ∩ Ioi 0) :=
    (isOpen_lt continuous_const hc).inter isOpen_Ioi
  apply mul_pos (mul_pos (by positivity) (kappa_pos d))
  apply (setIntegral_pos_iff_support_of_nonneg_ae hn (moment_integrable d h e hp)).mpr
  exact lt_of_lt_of_le (ho.measure_pos volume ⟨1/2,hhalf,show (0:ℝ) < 1/2 by norm_num⟩)
    (measure_mono fun x hx => ⟨ne_of_gt hx.1,(mem_Ioi.mp hx.2).le⟩)

theorem weight_pos (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {α p : ℝ} (hα : α ∈ Ico (0:ℝ) 1) (hp : 0 < p) (v : primitive d) :
    0 < weight A α p v :=
  mul_pos (Real.rpow_pos_of_pos (ht_pos v) _) (radialMoment_pos hd hN ha hα hp v _)

theorem supercritical_coefficient (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    (hf : (range (orbit (d := d) N)).Finite)
    {α p : ℝ} (hα : α ∈ Ico (0:ℝ) 1) (hp : (d:ℝ) < p) :
    Summable (weight A α p) ∧ 0 < ∑' v, weight A α p v := by
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg d) hp
  obtain ⟨S,hS,_,hs⟩ := spectrum_representatives hd hN ha hf
  let J := fun v : primitive d => fun e : Prop => radialMoment d (spectrum A v) α e p
  obtain ⟨C,hC⟩ := (hS.image fun v => max (J v True) (J v False)).bddAbove
  have hb (v : primitive d) (e : Prop) : J v e ≤ C := by
    obtain ⟨u,hu,he⟩ := hs v
    apply le_trans _ (hC ⟨u,hu,rfl⟩)
    dsimp only [J]
    rw [he]
    by_cases h : e
    · rw [eq_true h]
      exact le_max_left _ _
    · rw [eq_false h]
      exact le_max_right _ _
  have hpos := weight_pos hd hN ha hα hp0
  have ht := height_series (d := d) (a := -((d:ℝ)+p)/2) (by linarith)
  have hw : Summable (weight A α p) :=
    Summable.of_nonneg_of_le (fun v => (hpos v).le)
      (fun v => mul_le_mul_of_nonneg_left (hb v _) (Real.rpow_nonneg (ht_pos v).le _))
      (ht.mul_right C)
  obtain ⟨w,_⟩ := ha
  exact ⟨hw,(hpos w).trans_le (hw.le_tsum w (fun v _ => (hpos v).le))⟩

end SharpDistanceProfilesRationalPointsSpheres
