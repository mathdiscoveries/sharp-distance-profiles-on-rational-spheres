/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.MotionGroup

/-!
# A bounded neighborhood invariant on the right by rotations

The forward images of the sums and differences of the time and
space basis vectors bound every entry in terms of the time entry.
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
local notation "G" d:max => (motions d)
local notation "e₀" d:max => (Pi.single (last d) 1 : Ix d → ℝ)


theorem motion_entries (g : G d) (i j : Ix d) :
    |g.val i j| ≤ g.val (last d) (last d) := by
  have h (k : Fin (d+1)) : |g.val i (last d)| ≤ g.val (last d) (last d) ∧
      |g.val i k.castSucc| ≤ g.val (last d) (last d) := by
    let u : Ix d → ℝ := Pi.single k.castSucc 1
    have hp : future d (e₀ d + u) := by
      simp [future,lorentz,u,Pi.single_apply,Fin.castSucc_ne_last,(Fin.castSucc_ne_last _).symm]
    have hm : future d (e₀ d - u) := by
      simp [future,lorentz,u,Pi.single_apply,Fin.castSucc_ne_last,(Fin.castSucc_ne_last _).symm]
    have a := future_bound ((g.property.2.2 _).mpr hp) i
    have b := future_bound ((g.property.2.2 _).mpr hm) i
    simp [u,mulVec_add,mulVec_sub,abs_le] at a b
    rw [abs_le,abs_le]
    constructor <;> constructor <;> linarith
  exact Fin.lastCases (h 0).1 (fun k => (h k).2) j

theorem time_box (d : ℕ) (μ : Measure (G d)) [μ.IsHaarMeasure] :
    let B := {g : G d | g.val (last d) (last d) < 2}
    MeasurableSet B ∧ 0 < μ B ∧ μ B < ∞ := by
  intro B
  have h : IsOpen B := isOpen_lt (continuous_subtype_val.matrix_elem _ _) continuous_const
  have hk : IsCompact {g : G d | ∀ i j, g.val i j ∈ Icc (-2:ℝ) 2} :=
    (motions_closed d).isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc.matrix
  refine ⟨h.measurableSet,h.measure_pos μ ⟨1,?_⟩,lt_of_le_of_lt (measure_mono ?_) hk.measure_lt_top⟩
  · change (1 : Mat d) (last d) (last d) < 2
    simp
  · intro g hg i j
    exact abs_le.mp ((motion_entries g i j).trans (le_of_lt hg))
end SharpDistanceProfilesRationalPointsSpheres
