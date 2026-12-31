/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Rotations
public import SharpDistanceProfilesRationalPointsSpheres.SphericalLaw

/-!
# Distance tails from an open-set estimate

The sampling rotations and axial transformations can be chosen
independently of the permission set and height fraction.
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
local notation "axis" d:max => Fin.castSucc (Fin.last d)local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

theorem law_of_open_bound (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    (μ : Measure (Quotient (cosetRel d N))) [IsProbabilityMeasure μ]
    (hi : ∀ (a : motions d) (E : Set (Quotient (cosetRel d N))),
      MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E)
    (hop : ∀ k : Sphere d → motions d, Measurable k →
      (∀ x y, ((k x).val *ᵥ y) (Fin.last (d+1)) = y (Fin.last (d+1)) ∧
        ((k x).val *ᵥ y) (Fin.castSucc (Fin.last d)) =
          -∑ i : Fin (d+1), y i.castSucc * x.val i) →
      ∀ a : ℝ → motions d, (∀ T > 0, ∀ y, forward ((a T).val *ᵥ y) = backward y / T ∧
        backward ((a T).val *ᵥ y) = T * forward y) →
      ∀ U : Set (Quotient (cosetRel d N)), IsOpen U → ∀ r : ℝ, r < μ.real U →
        ∀ᶠ T in (atTop : Filter ℝ), r < ((sigma d).map (fun x =>
          Quotient.mk (cosetRel d N) ⟨_,motion_comp (a T) (k x)⟩)).real U)
    {α : ℝ} (hα : α ∈ Ico (0:ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun T => tail A (α*T) T t) atTop
      (𝓝 (μ.real {q | ENNReal.ofReal t < limitY A α q})) := by
  obtain ⟨k,hk,he⟩ := sphere_rotations hd
  obtain ⟨a,ha'⟩ := axial_family hd
  let : IsProbabilityMeasure (sigma d) := sigma_probability d
  exact law_of_spherical_averages hd hN ha μ hi (sigma d) k hk id (MeasurePreserving.id _)
    (Eventually.of_forall he) a ha' (hop k hk he a ha') hα ht
end SharpDistanceProfilesRationalPointsSpheres
