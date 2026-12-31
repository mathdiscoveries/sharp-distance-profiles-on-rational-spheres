/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.MovingHit
public import SharpDistanceProfilesRationalPointsSpheres.AxialFamily
public import SharpDistanceProfilesRationalPointsSpheres.Portmanteau
public import SharpDistanceProfilesRationalPointsSpheres.Avoidance

/-!
# Convergence of strict tails from spherical equidistribution

Assume an invariant quotient probability and a probability on rotations
that samples the sphere uniformly. The lower bound on open sets for the
boosted rotation averages suffices at every nonnegative threshold.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Ix" d:max => Fin (d+2)
local notation "Mat" d:max => Matrix (Ix d) (Ix d) ℝ
local notation "ZMat" d:max => Matrix (Ix d) (Ix d) ℤ
local notation "last" d:max => Fin.last (d+1)
open Matrix
open scoped Topology
local notation "axis" d:max => Fin.castSucc (Fin.last d)
local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

theorem moving_measurable (d : ℕ) (α t T : ℝ) : MeasurableSet (moving (d := d) α t T) := by
  have hf : Measurable (forward (d := d)) := by unfold forward; fun_prop
  have hb : Measurable (backward (d := d)) := by unfold backward; fun_prop
  have hh := hf.add (hb.div_const (T^2))
  exact (measurableSet_le measurable_const hh).inter
    ((measurableSet_le hh measurable_const).inter
      (measurableSet_le (measurable_const.mul hb) (measurable_const.mul hh)))

theorem translated_measurable (a : motions d) (N : ℕ) :
    Measurable (fun k : motions d =>
      Quotient.mk (cosetRel d N) ⟨_,motion_comp a k⟩) := by
  apply measurable_quotient_mk''.comp
  exact (Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _).measurable

theorem law_of_spherical_averages (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    (μ : Measure (Quotient (cosetRel d N))) [IsProbabilityMeasure μ]
    (hi : ∀ (a : motions d) (E : Set (Quotient (cosetRel d N))),
      MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E)
    {Ω : Type} [MeasurableSpace Ω] (κ : Measure Ω) [IsProbabilityMeasure κ]
    (rot : Ω → motions d) (hrot : Measurable rot)
    (x : Ω → Sphere d) (hx : MeasurePreserving x κ (sigma d))
    (hk : ∀ᵐ k ∂κ, ∀ y : Ix d → ℝ, ((rot k).val *ᵥ y) (last d) = y (last d) ∧
      ((rot k).val *ᵥ y) (axis d) = -∑ i : Fin (d+1), y i.castSucc * (x k).val i)
    (a : ℝ → motions d)
    (hb : ∀ T > 0, ∀ y, forward ((a T).val *ᵥ y) = backward y / T ∧
      backward ((a T).val *ᵥ y) = T * forward y)
    (hop : ∀ U : Set (Quotient (cosetRel d N)), IsOpen U → ∀ r : ℝ, r < μ.real U →
      ∀ᶠ T in (atTop : Filter ℝ), r < (κ.map (fun k =>
        Quotient.mk (cosetRel d N) ⟨_,motion_comp (a T) (rot k)⟩)).real U)
    {α : ℝ} (hα : α ∈ Ico (0:ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun T => tail A (α*T) T t) atTop
      (𝓝 (μ.real {q | ENNReal.ofReal t < limitY A α q})) := by
  let f (T : ℝ) (k : Ω) := Quotient.mk (cosetRel d N) ⟨_,motion_comp (a T) (rot k)⟩
  have hmf (T) : Measurable (f T) := (translated_measurable (a T) N).comp hrot
  let ν (T : ℝ) := κ.map (f T)
  let E (T : ℝ) := (rayEvent A (moving α t T))ᶜ
  have hm (T) : MeasurableSet (E T) :=
    (ray_event_measurable A (moving_measurable d α t T)).compl
  have hf : ∀ᶠ T in atTop, IsProbabilityMeasure (ν T) := Eventually.of_forall fun T =>
    (Measure.isProbabilityMeasure_map_iff (hmf T).aemeasurable).mpr
      inferInstance
  have H := moving_probability μ ν hop hf hm
    (measurableSet_lt measurable_const (limitY_measurable A α)) (avoidance_stable hd μ hi A α ht)
  apply H.congr'
  filter_upwards [windows_nonempty hd hN ha hα] with T hT
  let D := {z | ENNReal.ofReal t < ENNReal.ofReal T * nearest A (α*T) T z}
  have hD : MeasurableSet D := measurableSet_lt measurable_const
    (measurable_const.mul (nearest_continuous _ _ _).measurable)
  change (κ.map (f T) (E T)).toReal = (sigma d D).toReal
  rw [← hx.map_eq,Measure.map_apply hx.measurable hD,
    Measure.map_apply (hmf T) (hm T)]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hk] with k h
  exact propext (moving_hit hT.1 ht (hT.2 _ le_rfl) (x k) ⟨_,motion_comp (a T) (rot k)⟩
    (rotating_chord hT.1 (a T) (rot k) (x k) (hb T hT.1) h)).symm

end SharpDistanceProfilesRationalPointsSpheres
