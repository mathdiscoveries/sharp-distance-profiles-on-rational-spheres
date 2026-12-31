/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.LegPermission
public import SharpDistanceProfilesRationalPointsSpheres.IntegralShear
public import SharpDistanceProfilesRationalPointsSpheres.TransportCounts
public import SharpDistanceProfilesRationalPointsSpheres.PermissionCount

/-!
# Shear invariance of the binary density sums

Recover both sums by counting the permission sets. The integral shear
carries one test to the other, so the common strict-tail law at level
one quarter identifies the sums.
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

theorem shear_invariance {j : ℕ} (hc : ∀ i ∈ range (orbit (d := 2) (2^j)),
    Tendsto (scaledCount i) atTop (𝓝 (density i)))
    (μ : Measure (Quotient (cosetRel 2 (2^j)))) [IsProbabilityMeasure μ]
    (hi : ∀ (a : motions 2) (E : Set (Quotient (cosetRel 2 (2^j)))),
      MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E)
    (hlaw : ∀ C : Set (Fin 4 → ZMod (2^j)), (∃ v, allowed C v) →
      ∀ μ : Measure (Quotient (cosetRel 2 (2^j))), IsProbabilityMeasure μ →
        (∀ (a : motions 2) (E : Set (Quotient (cosetRel 2 (2^j)))),
          MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E) →
        Tendsto (fun T => tail C 0 T (1/4)) atTop
          (𝓝 (μ.real {q | ENNReal.ofReal (1/4) < limitY C 0 q})))
    (i k : Fin 3) (hik : i ≠ k) (l r : ℕ) (hl : l ≤ j) (hr : r ≤ j) (m : ℤ) :
    (∑' o : ↥(range (orbit (d := 2) (2^j))),
      density o.val * legIndicator i k l r m o.property.choose) =
    (∑' o : ↥(range (orbit (d := 2) (2^j))),
      density o.val * legIndicator i k l r 0 o.property.choose) := by
  have hn : 1 ≤ 2^j := one_le_pow₀ (by decide)
  obtain ⟨C,hC⟩ := leg_permission i k hl hr m
  obtain ⟨D,hD⟩ := leg_permission i k hl hr 0
  obtain ⟨g,hg,he⟩ := integral_shear i k hik m
  apply counts_invariant (by decide) hn μ hi hlaw
    (permission_count hn hc hC) (permission_count hn hc hD) hg
  intro v w hv
  obtain ⟨hx,hy⟩ := he v w hv
  have e : legIndicator i k l r m v = legIndicator i k l r 0 w := by
    rw [legIndicator_zero,hx,hy]
    rfl
  rw [hC,hD] at e
  by_cases h : allowed C v <;> by_cases h' : allowed D w <;> simp [h,h'] at e ⊢

end SharpDistanceProfilesRationalPointsSpheres
