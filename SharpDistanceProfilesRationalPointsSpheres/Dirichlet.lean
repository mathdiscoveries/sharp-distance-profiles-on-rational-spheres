/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Isotropic
public import SharpDistanceProfilesRationalPointsSpheres.Boost

/-!
# Approximation in the chord metric

Boost in the direction of the observation point and choose a bounded
primitive ray. Its time coordinate bounds the initial height and the
scaled chord simultaneously.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1
local notation "Ix" d:max => Fin (d+2)
local notation "Mat" d:max => Matrix (Ix d) (Ix d) ℝ
local notation "ZMat" d:max => Matrix (Ix d) (Ix d) ℤ
local notation "last" d:max => Fin.last (d+1)
open Matrix
local notation "realM" => (RingHom.mapMatrix (Int.castRingHom ℝ))
local notation "realV" => (fun (z : Ix d → ℤ) (i : Ix d) => (z i : ℝ))

theorem chord_cross (x : Sphere d) (v : primitive d) :
    (∑ i : Fin (d+1), (v.val i.castSucc : ℝ) * x.val i) =
    height v * (1 - dist x.val (direction v) ^ 2 / 2) := by
  have hv := ht_pos v
  have hu : ∑ i, direction v i ^ 2 = 1 := unit_sum ⟨_,direction_sphere v⟩
  have cross : (∑ i, direction v i * x.val i) =
      (∑ i : Fin (d+1), (v.val i.castSucc : ℝ) * x.val i) / height v := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
  rw [dist_comm,dist_eq_norm,EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.sub_apply,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    hu,unit_sum x,mul_assoc,← Finset.mul_sum,cross]
  field_simp
  ring

theorem boost_bounds {U B h r : ℝ} (hu : 2 ≤ U) (hb : 0 < B) (hh : 0 < h)
    (hs : ((U^2+1)*h - (U^2-1)*(h*(1-r^2/2))) / (2*U) ≤ B) :
    h ≤ B*U ∧ Real.sqrt (h*(B*U)) * r ≤ Real.sqrt (8*B^2) := by
  have hu' : 0 < U := by linarith
  have ha := (div_le_iff₀ (by positivity : 0 < 2*U)).mp hs
  have hr : 0 ≤ (U^2-2)*h*r^2 :=
    mul_nonneg (mul_nonneg (by nlinarith) hh.le) (sq_nonneg _)
  have he : h*U^2*r^2 ≤ 8*B*U := by linarith
  constructor
  · nlinarith [show 0 ≤ h*U^2*r^2 by positivity]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  apply le_of_mul_le_mul_right _ hu'
  nlinarith only [mul_le_mul_of_nonneg_right he hb.le]

theorem sphere_approximation (u : primitive d) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X in (atTop : Filter ℝ), ∀ x : Sphere d,
      ∃ v : primitive d, height v ≤ X ∧
        Real.sqrt (height v * X) * dist x.val (direction v) ≤ D := by
  obtain ⟨B,hB,h⟩ := short_ray u
  refine ⟨Real.sqrt (8*B^2),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*B)] with X hX
  intro x
  let U := X/B
  have hu : 2 ≤ U := (le_div_iff₀ hB).mpr hX
  obtain ⟨g,hg,ht⟩ := sphere_boost x (show 0 < U by linarith)
  obtain ⟨v,hv⟩ := h g hg
  have hs := (le_abs_self _).trans (hv (last d))
  rw [(ht _).1] at hs
  change ((U^2+1)*height v - (U^2-1)*
    (∑ i : Fin (d+1), (v.val i.castSucc : ℝ) * x.val i)) / (2*U) ≤ B at hs
  rw [chord_cross] at hs
  have hc := boost_bounds hu hB (ht_pos v) hs
  rw [show B*U = X from mul_div_cancel₀ _ hB.ne'] at hc
  exact ⟨v,hc⟩

end SharpDistanceProfilesRationalPointsSpheres
