/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Mirror

/-!
# A measurable choice of rotations

Use the columns of the reflection formula for measurability, then
correct orientation in a coordinate transverse to the axis.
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

theorem sphere_rotations (hd : 1 ≤ d) :
    ∃ k : Sphere d → motions d, Measurable k ∧
      ∀ x y, ((k x).val *ᵥ y) (last d) = y (last d) ∧
        ((k x).val *ᵥ y) (axis d) = -∑ i : Fin (d+1), y i.castSucc * x.val i := by
  choose g hg hform haxis using fun x : Sphere d => mirror_matrix x
  choose k hk he using fun x => orient_axis hd (hform x)
    (fun y hy => by rw [(haxis x y).1]; exact hy.1)
  refine ⟨k,?_,fun x y => ⟨(he x y).1.trans (haxis x y).1,(he x y).2.trans (haxis x y).2⟩⟩
  have hm : Measurable g := by
    apply Measurable.of_eval_matrix
    intro i j
    let y : Ix d → ℝ := Pi.single j (1:ℝ)
    have e (x) : g x i j = (g x *ᵥ y) i := by simp [y]
    simp_rw [e,hg,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    have hu (j : Ix d) : Measurable (fun x : Sphere d => Fin.snoc (α := fun _ => ℝ)
        (fun l => x.val l + if l = Fin.last d then 1 else 0) 0 j) := by
      cases j using Fin.lastCases <;> simp only [Fin.snoc_last,Fin.snoc_castSucc] <;> fun_prop
    unfold lorentz
    fun_prop
  have hd' : Continuous (fun m : Mat d =>
      diagonal (fun j : Ix d => if j = Fin.castSucc (0 : Fin (d+1)) then m.det else 1) * m) := by
    apply Continuous.mul _ continuous_id
    apply continuous_matrix
    intro i j
    by_cases hij : i = j
    · subst j
      simp only [diagonal_apply_eq]
      split <;> first | exact continuous_const | exact continuous_id.matrix_det
    · simp only [diagonal_apply_ne _ hij]; exact continuous_const
  have hh : Measurable (fun x => (k x).val) := by
    simp_rw [hk]
    exact hd'.measurable.comp hm
  exact hh.subtype_mk
end SharpDistanceProfilesRationalPointsSpheres
