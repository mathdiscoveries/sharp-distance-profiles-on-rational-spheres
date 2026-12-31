/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.GaussianAverage

/-!
# Unrestricted primitive count on the two-sphere

Invert the Gaussian average in the four-ball count, then remove the
half-scale term coming from the two possible parities of the axis.
This argument needs no orbit-count asymptotics.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology
local notation "GZ" => GaussianInt

local notation "NZ" => {a : GZ // a ≠ 0}

theorem unrestricted_count : Tendsto (scaledCount (d := 2) univ) atTop
    (𝓝 (3 / (2 * ∑' l, catalanTerm l))) := by
  let S := scaledCount (d := 2) univ
  let c := 3 / (2 * ∑' l, catalanTerm l)
  let f (T : ℝ) := S T - c
  let g (T : ℝ) := (f T + f (T/2) / 2) / 3
  have hp : 0 < c := by have := catalan_pos; unfold c; positivity
  have hf (T : ℝ) (hT : 0 < T) : |f T| ≤ 125 + c := by
    have h₁ : 0 ≤ S T := by unfold S scaledCount; positivity
    have h₂ : S T ≤ 125 := by
      refine (div_le_iff₀ (by positivity : 0 < T^2)).mpr ?_
      convert height_count {v ∈ (univ : Set (primitive 2)) | height v ≤ T} hT.le
        (fun v hv => hv.2) using 1
      norm_num
    unfold f
    rw [abs_le]
    constructor <;> linarith
  have hg (T : ℝ) (hT : 0 < T) : |g T| ≤ 125 + c := by
    obtain ⟨ha,hb⟩ := abs_le.mp (hf T hT)
    obtain ⟨ha',hb'⟩ := abs_le.mp (hf _ (half_pos hT))
    unfold g
    rw [abs_le]
    constructor <;> linarith
  have he : 4 * ((∑' l, catalanTerm l) * (Real.pi^2 / 6)) * (c/2) = Real.pi^2/2 := by
    have := catalan_pos
    unfold c
    field_simp
    ring
  have H : Tendsto g atTop (𝓝 0) := by
    apply undo_gaussian hg
    have hl := chart_count_limit.sub (tendsto_const_nhds (x := Real.pi^2/2))
    rw [sub_self] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    let W (a : NZ) := ((a.val.norm:ℝ)^2)⁻¹
    have hu : HasSum (fun a : NZ => W a * (c/2)) (Real.pi^2/2) := he ▸ gaussian_series.mul_right (c/2)
    have hs : Summable (fun a : NZ => W a * g (T / a.val.norm)) := by
      apply Summable.of_norm_bounded (gaussian_series.summable.mul_right (125+c))
      intro a
      have ha : (0:ℝ) < a.val.norm := Int.cast_pos.mpr (GaussianInt.norm_pos.mpr a.property)
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ W a by unfold W; positivity)]
      exact mul_le_mul_of_nonneg_left (hg _ (div_pos hT ha)) (by unfold W; positivity)
    rw [sub_eq_iff_eq_add,← hu.tsum_eq,← tsum_div_const]
    refine Eq.trans ?_ (hs.tsum_add hu.summable)
    refine tsum_congr fun a => ?_
    rw [chart_formula]
    have ha : (0:ℝ) < a.val.norm := Int.cast_pos.mpr (GaussianInt.norm_pos.mpr a.property)
    unfold W g f S
    field_simp
    ring
  have h : Tendsto f atTop (𝓝 0) := by
    apply remove_dilations (w := fun _ : Unit => (1:ℝ)/2) (b := fun _ => 2) (a := 1)
      (W := 1/2) (by simp)
      (by intro; norm_num) (by intro; norm_num) (by norm_num) hf
    have ht := H.mul_const 3
    rw [zero_mul] at ht
    refine ht.congr' (Eventually.of_forall fun T => ?_)
    simp [g,tsum_fintype]
    ring
  simpa [f,S,c] using h.add_const c

end SharpDistanceProfilesRationalPointsSpheres
