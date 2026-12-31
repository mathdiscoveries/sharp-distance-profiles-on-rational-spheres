/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.SquareMove

/-!
# Squared oscillation about a local average
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem average_square (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ}
    (hm : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (∫ x, f x ∂μ)^2 ≤ ∫ x, f x^2 ∂μ := by
  let c := ∫ x, f x ∂μ
  have h := bounded_int (μ := μ) hm hb
  have e : Integrable (fun x => f x ^ 2 - (2*c)*f x) μ :=
    (square_int hm hb).sub (h.const_mul _)
  have hv : 0 ≤ ∫ x, (f x ^ 2 - (2*c)*f x) + c^2 ∂μ :=
    integral_nonneg fun x => by simp only [Pi.zero_apply]; nlinarith [sq_nonneg (f x-c)]
  rw [integral_add e (integrable_const _),integral_sub (square_int hm hb) (h.const_mul _),
    integral_const_mul,integral_const,probReal_univ,one_smul] at hv
  unfold c at hv
  linarith

theorem preserve_integral {μ : Measure X} {g : X → X} (hg : MeasurePreserving g μ μ)
    {f : X → ℝ} (hf : Measurable f) :
    (∫ x, f (g x) ∂μ) = ∫ x, f x ∂μ := by
  have h := integral_map hg.measurable.aemeasurable
    (hf.aestronglyMeasurable (μ := μ.map g))
  rw [hg.map_eq] at h
  exact h.symm

end SharpDistanceProfilesRationalPointsSpheres
