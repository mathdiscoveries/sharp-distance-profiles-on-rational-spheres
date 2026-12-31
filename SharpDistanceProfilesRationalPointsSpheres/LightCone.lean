/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Descent
public import Mathlib.Topology.Instances.Matrix

/-!
# Local finiteness in light-cone coordinates

Both null coordinates are nonnegative. Bounding their sum in a neighborhood
of a representative restricts the original primitive vectors to a finite set.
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

/-- Forward null coordinate U along the last spatial axis. -/
def forward (y : Ix d → ℝ) : ℝ := (y (last d) + y (axis d))/2

/-- Backward null coordinate W along the last spatial axis. -/
def backward (y : Ix d → ℝ) : ℝ := (y (last d) - y (axis d))/2

/-- The real ray representative obtained by acting on an integral vector. -/
def rayImage (g : motions d) (w : primitive d) : Ix d → ℝ :=
  g.val *ᵥ (fun i => (w.val i : ℝ))

theorem ray_future (g : motions d) (w : primitive d) : future d (rayImage g w) :=
  (g.property.2.2 _).mpr ((future_cast w.val).mpr ⟨w.property.1,w.property.2.1⟩)

theorem future_bound {y : Ix d → ℝ} (hy : future d y) (i : Ix d) :
    |y i| ≤ y (last d) := by
  refine Fin.lastCases (by rw [abs_of_pos hy.1]) (fun j => ?_) i
  rw [← sq_le_sq₀ (abs_nonneg _) hy.1.le,sq_abs]
  have e := hy.2
  simp only [lorentz,← sq,sub_eq_zero] at e
  rw [e]
  exact Finset.single_le_sum (f := fun l : Fin (d+1) => y l.castSucc ^ 2)
    (fun l _ => sq_nonneg _) (Finset.mem_univ j)

theorem null_coordinates {y : Ix d → ℝ} (hy : future d y) :
    0 ≤ forward y ∧ 0 ≤ backward y ∧ forward y + backward y = y (last d) := by
  obtain ⟨h,k⟩ := abs_le.mp (future_bound hy (axis d))
  unfold forward backward
  exact ⟨by linarith,by linarith,by ring⟩

theorem ray_continuous (w : primitive d) (i : Ix d) :
    Continuous (fun g : motions d => rayImage g w i) := by
  unfold rayImage Matrix.mulVec dotProduct
  exact continuous_finsetSum _ fun j _ =>
    (continuous_subtype_val.matrix_elem _ _).mul continuous_const

/-- Local finite list in the passage from the moving region to the fixed one. -/
theorem ray_list (g : motions d) (B : ℝ) :
    ∃ s : Finset (primitive d), ∀ᶠ a in 𝓝 g, ∀ w : primitive d,
      rayImage a w (last d) ≤ B → w ∈ s := by
  let C (a : motions d) := ∑ i, |a.val.adjugate (last d) i| * B
  have hc : Continuous C := continuous_finsetSum _ fun i _ =>
    (continuous_subtype_val.matrix_adjugate.matrix_elem _ _).abs.mul continuous_const
  refine ⟨(finite_section (d := d) (C g + 1)).toFinset,?_⟩
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (lt_add_one (C g)))] with a ha
  intro w hw
  rw [Set.Finite.mem_toFinset]
  change height w ≤ C g + 1
  apply le_trans _ (le_of_lt (show C a < C g + 1 from ha))
  have he : height w = (a.val.adjugate *ᵥ rayImage a w) (last d) := by
    rw [rayImage,mulVec_mulVec,adjugate_mul,a.property.1,one_smul,one_mulVec]
    rfl
  rw [he]
  unfold C Matrix.mulVec dotProduct
  apply Finset.sum_le_sum
  intro i _
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((future_bound (ray_future a w) i).trans hw)
    (abs_nonneg _)

end SharpDistanceProfilesRationalPointsSpheres
