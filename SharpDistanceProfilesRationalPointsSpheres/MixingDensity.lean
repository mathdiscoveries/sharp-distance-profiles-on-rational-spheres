/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.LayerCake
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Mixing from absolutely continuous initial distributions

Integrating the intersections with level sets of a probability density
transfers mixing of events to convergence from that initial law.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology

theorem mixing_density {X : Type} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ν ≪ μ)
    (F : ℝ → Set X) {c : ℝ}
    (hm : ∀ E : Set X, MeasurableSet E →
      Tendsto (fun t => μ.real (E ∩ F t)) atTop (𝓝 (μ.real E * c))) :
    Tendsto (fun t => ν.real (F t)) atTop (𝓝 c) := by
  let f (x : X) := (ν.rnDeriv μ x).toReal
  let E (s : ℝ) := {x | s < f x}
  have he (s) : MeasurableSet (E s) :=
    measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have eq (S : Set X) : ν.real S = ∫ s in Ioi 0, μ.real (E s ∩ S) := by
    have hi : Integrable f (μ.restrict S) :=
      Measure.integrableOn_toReal_rnDeriv (measure_ne_top ν S)
    have hn : 0 ≤ᵐ[μ.restrict S] f := ae_of_all _ fun _ => ENNReal.toReal_nonneg
    have e : ∫ x in S, f x ∂μ = ν.real S := by
      unfold f
      rw [Measure.setIntegral_toReal_rnDeriv_eq_withDensity,Measure.withDensity_rnDeriv_eq _ _ h]
    rw [← e,hi.integral_eq_integral_meas_lt hn]
    exact integral_congr_ae (ae_of_all _ fun s => by
      change (μ.restrict S (E s)).toReal = _
      rw [Measure.restrict_apply (he s)]; rfl)
  have eo := eq univ
  simp only [probReal_univ,inter_univ] at eo
  have hi : IntegrableOn (fun s => μ.real (E s)) (Ioi 0) :=
    Integrable.of_integral_ne_zero (eo.symm.trans_ne one_ne_zero)
  have et : (∫ s in Ioi 0, μ.real (E s) * c) = c := by
    rw [integral_mul_const,← eo,one_mul]
  have ee (t : ℝ) := eq (F t)
  simp_rw [ee]
  rw [← et]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s => μ.real (E s)) ?_ ?_ hi (ae_of_all _ fun s => hm _ (he s))
  · refine Eventually.of_forall fun t => Measurable.aestronglyMeasurable ?_
    exact Antitone.measurable (fun _ _ hst =>
      measureReal_mono (fun _ h' => ⟨lt_of_le_of_lt hst h'.1,h'.2⟩) (measure_ne_top _ _))
  · refine Eventually.of_forall fun t => ae_of_all _ fun s => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono inter_subset_left

end SharpDistanceProfilesRationalPointsSpheres
