/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.LayerCake
public import SharpDistanceProfilesRationalPointsSpheres.Windows

/-!
# Subcritical moment convergence from tail estimates

For a fixed fraction in the half-open unit interval, pointwise convergence
of the tails and an eventual uniform decay estimate suffice to pass to every
positive moment of order below the dimension.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology
local notation "Sphere" d:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1

theorem scaled_power_tail {T L p t : ℝ} (hT : 0 ≤ T)
    (hf : ∀ x : Sphere d, nearest A L T x < ∞) (hp : 0 < p) (ht : 0 < t) :
    (sigma d).real {x | t < (T * (nearest A L T x).toReal)^p} = tail A L T (t ^ p⁻¹) := by
  have := sigma_probability d
  have h : ∀ᵐ x ∂sigma d, ENNReal.ofReal T * nearest A L T x < ∞ :=
    Eventually.of_forall fun x => ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hf x)
  simpa only [tail,ENNReal.toReal_mul, ENNReal.toReal_ofReal hT] using
    strict_power_tail (Y := fun x => ENNReal.ofReal T * nearest A L T x) h hp ht

theorem subcritical_moments (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {α B : ℝ} (hα : α ∈ Ico (0:ℝ) 1)
    (μ : Measure (Quotient (cosetRel d N))) [IsProbabilityMeasure μ]
    (hb : ∀ᶠ T in (atTop : Filter ℝ), ∀ t : ℝ, 0 ≤ t →
      tail A (α*T) T t ≤ B / (max 1 t)^d)
    (hl : ∀ t : ℝ, 0 ≤ t → Tendsto (fun T => tail A (α*T) T t) atTop
      (𝓝 (μ.real {q | ENNReal.ofReal t < limitY A α q}))) :
    ∀ p ∈ Ioo (0 : ℝ) d,
      Integrable (fun q => (limitY A α q).toReal ^ p) μ ∧
      Tendsto (moment A α p) atTop (𝓝 (∫ q, (limitY A α q).toReal ^ p ∂μ)) := by
  have := sigma_probability d
  have hf := limit_finite_of_tails hd μ hb hl
  intro p hp
  refine integral_of_strict_tails (ν := sigma d)
    (F := fun T x => (T * (nearest A (α*T) T x).toReal)^p)
    ((limitY_measurable A α).ennreal_toReal.pow_const p)
    (Eventually.of_forall fun q => Real.rpow_nonneg ENNReal.toReal_nonneg _)
    (power_tail_integrable hp B) ?_ ?_
  · filter_upwards [hb,window_moments hd hN ha hα,eventually_ge_atTop 0] with T h hw ht
    refine ⟨hw.2.2 p hp.1,Eventually.of_forall fun x =>
      Real.rpow_nonneg (mul_nonneg ht ENNReal.toReal_nonneg) _,?_⟩
    intro t ht'
    rw [scaled_power_tail ht hw.1 hp.1 ht']
    exact h _ (Real.rpow_nonneg ht'.le _)
  · intro t ht
    rw [strict_power_tail hf hp.1 ht]
    apply (hl (t ^ p⁻¹) (Real.rpow_nonneg ht.le _)).congr'
    filter_upwards [window_moments hd hN ha hα,eventually_ge_atTop 0] with T hw hT
    exact (scaled_power_tail hT hw.1 hp.1 ht).symm

end SharpDistanceProfilesRationalPointsSpheres
