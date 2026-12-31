/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Projection
public import SharpDistanceProfilesRationalPointsSpheres.Orientation
public import Mathlib.MeasureTheory.Group.ModularCharacter

/-!
# Topological group of real motions

The adjugate gives a continuous inverse. Closedness uses a future ray
to distinguish the two time orientations.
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

theorem motion_adjugate (g : motions d) : g.val.adjugate ∈ motions d := by
  have hi : g.val * g.val.adjugate = 1 := by rw [mul_adjugate,g.property.1,one_smul]
  refine ⟨by rw [det_adjugate,g.property.1,one_pow],?_,?_⟩
  · intro x y
    rw [← g.property.2.1 (g.val.adjugate.mulVec x) (g.val.adjugate.mulVec y),
      mulVec_mulVec,mulVec_mulVec,hi,one_mulVec,one_mulVec]
  · intro x
    rw [← g.property.2.2 (g.val.adjugate.mulVec x), mulVec_mulVec,hi,one_mulVec]

scoped instance motionGroup (d : ℕ) : Group (motions d) where
  mul a b := ⟨_,motion_comp a b⟩
  one := ⟨_,(gamma_one d 1).1⟩
  inv a := ⟨_,motion_adjugate a⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.val b.val c.val)
  one_mul a := Subtype.ext (one_mul a.val)
  mul_one a := Subtype.ext (mul_one a.val)
  inv_mul_cancel a := Subtype.ext (by
    change a.val.adjugate * a.val = 1
    rw [adjugate_mul,a.property.1,one_smul])

scoped instance motionTopology (d : ℕ) : IsTopologicalGroup (motions d) where
  continuous_mul := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)) _
  continuous_inv := Continuous.subtype_mk continuous_subtype_val.matrix_adjugate _

theorem motions_closed (d : ℕ) : IsClosed (motions d) := by
  let v : Ix d → ℝ := Fin.snoc (α := fun _ => ℝ)
      (fun i => if i = Fin.last d then 1 else 0) 1
  have hv : future d v := by simp [future,lorentz,v]
  apply isClosed_iff_frequently.mpr
  intro g hg
  have hdet : g.det = 1 := isClosed_iff_frequently.mp
    (isClosed_eq (continuous_id (X := Mat d)).matrix_det continuous_const) g
      (hg.mono fun _ h => h.1)
  have hform (x y : Ix d → ℝ) : lorentz d (g *ᵥ x) (g *ᵥ y) = lorentz d x y := by
    apply isClosed_iff_frequently.mp
      (isClosed_eq (f := fun m : Mat d => lorentz d (m *ᵥ x) (m *ᵥ y)) _ continuous_const)
      g (hg.mono fun _ h => h.2.1 x y)
    unfold lorentz
    fun_prop
  refine ⟨hdet,hform,time_orientation hform hv ⟨?_,(hform v v).trans hv.2⟩⟩
  have hl : 0 ≤ (g *ᵥ v) (last d) := by
    apply isClosed_iff_frequently.mp
      (isClosed_le continuous_const (g := fun m : Mat d => (m *ᵥ v) (last d)) _)
      g (hg.mono fun _ h => ((h.2.2 v).mpr hv).1.le)
    fun_prop
  refine lt_of_le_of_ne hl (Ne.symm (null_height_ne ?_ ((hform v v).trans hv.2)))
  intro hz
  have he := congrArg (fun y => g.adjugate *ᵥ y) hz
  simp [mulVec_mulVec,adjugate_mul,hdet] at he
  exact hv.1.ne' (congrFun he _)

scoped instance motionLocalCompact (d : ℕ) : LocallyCompactSpace (motions d) := by
  let : LocallyCompactSpace (Mat d) := inferInstanceAs
    (LocallyCompactSpace (Ix d → Ix d → ℝ))
  exact (motions_closed d).locallyCompactSpace

scoped instance motionSecondCountable (d : ℕ) : SecondCountableTopology (motions d) := by
  let : SecondCountableTopology (Mat d) := inferInstanceAs
    (SecondCountableTopology (Ix d → Ix d → ℝ))
  infer_instance
end SharpDistanceProfilesRationalPointsSpheres
