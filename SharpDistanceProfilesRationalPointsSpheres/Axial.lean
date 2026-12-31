/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.CapBound
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Axial coordinates of a sector

Choose the first coordinate along the cap axis. Splitting off this
coordinate preserves volume and decomposes the squared norm additively.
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

theorem axial_coordinates (z : Space d) (hz : ‖z‖ = 1) :
    ∃ F : Space d ≃ₗ[ℝ] (ℝ × Plane d), MeasurePreserving F ∧ F z = (1,0) ∧
      ∀ x, ‖x‖^2 = (F x).1 ^ 2 + ‖(F x).2‖ ^ 2 := by
  let V := WithLp 2 (ℝ × Plane d)
  let f : V ≃ₗ[ℝ] (ℝ × Plane d) := WithLp.linearEquiv _ _ _
  have hn (x : V) : ‖x‖^2 = (f x).1 ^ 2 + ‖(f x).2‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs]
    rfl
  have hdim : Module.finrank ℝ V = d+1 := by
    rw [f.finrank_eq,Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin,add_comm]
  let g : Space d ≃ₗᵢ[ℝ] V :=
    ((stdOrthonormalBasis ℝ V).reindex (finCongr hdim)).repr.symm
  let p := f.symm (1,0)
  have he : ‖g z‖ = ‖p‖ := by
    have h := hn p
    rw [show f p = (1,0) from f.apply_symm_apply _] at h
    simp only [one_pow,norm_zero] at h
    rw [g.norm_map,hz]
    nlinarith [norm_nonneg p]
  obtain ⟨u,hu⟩ : ∃ u : V ≃ₗᵢ[ℝ] V, u (g z) = p := ⟨_,Submodule.reflection_sub he⟩
  let e := g.trans u
  refine ⟨e.toLinearEquiv.trans f, (WithLp.volume_preserving_ofLp ℝ (Plane d)).comp
    e.measurePreserving, ?_, ?_⟩
  · change f (u (g z)) = _
    rw [hu]
    exact f.apply_symm_apply _
  · intro x
    exact (congrArg (· ^ 2) (e.norm_map x).symm).trans (hn _)

theorem sector_probability (E : Set (Sphere d)) (hm : MeasurableSet E) :
    (sigma d).real E * volume.real (ball (0 : Space d) 1) =
      volume.real (Ioo (0:ℝ) 1 • (Subtype.val '' E)) := by
  have hv : 0 < volume.real (ball (0 : Space d) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  unfold sigma
  simp only [measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_inv,Measure.toSphere_apply' _ hm,Measure.toSphere_apply_univ,
    finrank_euclideanSpace_fin,ENNReal.toReal_natCast] at *
  field_simp

end SharpDistanceProfilesRationalPointsSpheres
