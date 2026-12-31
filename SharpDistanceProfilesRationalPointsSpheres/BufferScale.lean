/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Buffer
public import SharpDistanceProfilesRationalPointsSpheres.Closest

/-!
# Scaling the endpoint adjustment

The lower bound on the unrounded height and the gap between the
endpoints allow a single choice of the relative center-height cutoff.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

theorem buffer_scale {F ρ D : ℝ} (hF : 0 ≤ F) (hρ : ρ ∈ Ico (0 : ℝ) 1) (hD : 0 < D) :
    ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧
      ∀ᶠ T in (atTop : Filter ℝ), 0 < T ∧ F ≤ η * Real.sqrt T ∧
      ∀ L ∈ Icc 0 (ρ*T), ∀ K : ℝ, 0 < K → 2*T ≤ F^2*K →
      ∀ V : ℝ, 0 < V → V ≤ δ*T →
        Real.sqrt L + 2*(D*Real.sqrt V) ≤ Real.sqrt T ∧
        η * Real.sqrt T + 2*(D*Real.sqrt V) ≤ Real.sqrt K := by
  let η := min (1/(2*(F+1))) ((1-Real.sqrt ρ)/2)
  have hr : Real.sqrt ρ < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    simpa using hρ.2
  have hη : 0 < η := lt_min (by positivity) (by linarith)
  have hu : η*(2*(F+1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hv : η ≤ (1-Real.sqrt ρ)/2 := min_le_right _ _
  refine ⟨η,(η/(2*D))^2,hη,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),eventually_ge_atTop ((F/η)^2)] with T hT ht
  refine ⟨hT,?_,?_⟩
  · rw [mul_comm,← div_le_iff₀ hη]
    exact le_of_sq_le_sq (by rw [Real.sq_sqrt hT.le]; exact ht) (by positivity)
  intro L hL K hK htk V hV htV
  have h1 : Real.sqrt T ≤ F*Real.sqrt K := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hT.le,Real.sq_sqrt hK.le]
    linarith
  have h2 : Real.sqrt V ≤ η/(2*D)*Real.sqrt T := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hV.le,Real.sq_sqrt hT.le]
    exact htV
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h2
  have hl := Real.sqrt_le_sqrt hL.2
  rw [Real.sqrt_mul hρ.1] at hl
  constructor
  · linarith only [hl,h2,mul_le_mul_of_nonneg_right hv (Real.sqrt_nonneg T),
      mul_nonneg hη.le (Real.sqrt_nonneg T)]
  · linarith only [h2,mul_le_mul_of_nonneg_left h1 hη.le,
      mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg K),
      mul_nonneg hη.le (Real.sqrt_nonneg K)]

theorem lift_height (v : primitive d) (z : Sphere d) {T K r : ℝ} {n : ℕ}
    (hT : 0 < T) (hK : 0 < K)
    (hz : Real.sqrt (height v*T)*dist z.val (direction v) = r)
    (he : r^2*K = 2*(n : ℝ)*T) :
    Real.sqrt K*Real.sqrt (height v)*dist z.val (direction v) = Real.sqrt (2*(n : ℝ)) := by
  have hv := ht_pos v
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt hK.le,Real.sq_sqrt hv.le,Real.sq_sqrt (by positivity)]
  rw [← hz,mul_pow,Real.sq_sqrt (by positivity)] at he
  apply mul_right_cancel₀ hT.ne'
  linear_combination he

end SharpDistanceProfilesRationalPointsSpheres
