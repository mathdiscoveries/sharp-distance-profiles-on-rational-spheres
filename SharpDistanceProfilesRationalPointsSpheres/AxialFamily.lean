/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.AxisBoost
public import SharpDistanceProfilesRationalPointsSpheres.Dirichlet
public import SharpDistanceProfilesRationalPointsSpheres.RayEvents

/-!
# The height window in boosted coordinates

An axial boost after carrying the sampling direction to the south pole
gives the two identities for the original height and squared chord distance.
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

/-- The boost includes reversal of the north axis. -/
theorem axial_family (hd : 1 ≤ d) :
    ∃ a : ℝ → motions d, ∀ T > 0, ∀ y, forward ((a T).val *ᵥ y) = backward y / T ∧
      backward ((a T).val *ᵥ y) = T * forward y := by
  have h (T : ℝ) : ∃ a : motions d, 0 < T → ∀ y,
      forward (a.val *ᵥ y) = backward y / T ∧ backward (a.val *ᵥ y) = T * forward y := by
    by_cases ht : 0 < T
    · obtain ⟨a,ha⟩ := coordinate_boost hd (Fin.last d) (inv_pos.mpr ht)
      refine ⟨a,fun _ y => ?_⟩
      unfold forward backward
      rw [(ha y).1,(ha y).2,ite_eq_left rfl]
      constructor <;> field_simp <;> ring
    · exact ⟨⟨1,(gamma_one d 1).1⟩,fun h => (ht h).elim⟩
  exact Classical.axiomOfChoice h

theorem rotating_chord {T : ℝ} (ht : 0 < T) (a k : motions d) (x : Sphere d)
    (ha : ∀ y, forward (a.val *ᵥ y) = backward y / T ∧
      backward (a.val *ᵥ y) = T * forward y)
    (hk : ∀ y : Ix d → ℝ, (k.val *ᵥ y) (last d) = y (last d) ∧
      (k.val *ᵥ y) (axis d) = -∑ i : Fin (d+1), y i.castSucc * x.val i)
    (w : primitive d) :
    let y := rayImage ⟨_,motion_comp a k⟩ w
    forward y + backward y / T^2 = height w / T ∧
    4 * backward y = T * height w * dist x.val (direction w)^2 := by
  let u := fun i => (w.val i : ℝ)
  change forward ((a.val*k.val) *ᵥ u) + backward ((a.val*k.val) *ᵥ u) / T^2 = _ ∧
    4 * backward ((a.val*k.val) *ᵥ u) = _
  rw [← mulVec_mulVec,(ha _).1,(ha _).2]
  unfold forward backward
  rw [(hk u).1,(hk u).2]
  have he : ∑ i : Fin (d+1), u i.castSucc * x.val i =
      height w * (1 - dist x.val (direction w)^2/2) := chord_cross x w
  rw [he,show u (last d) = height w from rfl]
  constructor <;> field_simp <;> ring

end SharpDistanceProfilesRationalPointsSpheres
