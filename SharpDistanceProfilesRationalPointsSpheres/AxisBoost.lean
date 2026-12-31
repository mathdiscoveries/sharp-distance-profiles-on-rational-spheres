/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.LightCone
public import SharpDistanceProfilesRationalPointsSpheres.Boost
public import SharpDistanceProfilesRationalPointsSpheres.Orientation

/-!
# Coordinate boosts with determinant one

A sign correction off the north axis preserves both null coordinates.
We use the axial and transverse choices to move rays off boundary sets.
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

/-- Correct orientation without changing the coordinates used in the test. -/
theorem orient_axis (hd : 1 ≤ d) {g : Mat d}
    (hg : ∀ x y, lorentz d (g *ᵥ x) (g *ᵥ y) = lorentz d x y)
    (hf : ∀ y, future d y → 0 < (g *ᵥ y) (last d)) :
    ∃ a : motions d,
      a.val = diagonal (fun j : Ix d => if j = Fin.castSucc (0 : Fin (d+1)) then g.det else 1) * g ∧
      ∀ y, (a.val *ᵥ y) (last d) = (g *ᵥ y) (last d) ∧
      (a.val *ᵥ y) (axis d) = (g *ᵥ y) (axis d) := by
  let i : Ix d := Fin.castSucc (0 : Fin (d+1))
  have hi : last d ≠ i := (Fin.castSucc_ne_last _).symm
  have hj : axis d ≠ i := by intro e; have := congrArg Fin.val e; simp [i] at this; omega
  let f := fun j : Ix d => if j = i then g.det else 1
  let a := diagonal f * g
  have ha (y : Ix d → ℝ) (j : Ix d) : (a *ᵥ y) j = f j * (g *ᵥ y) j := by
    rw [show a = diagonal f * g from rfl,← mulVec_mulVec,mulVec_diagonal]
  have hh (y) : (a *ᵥ y) (last d) = (g *ᵥ y) (last d) := by simp [ha,f,hi]
  have hs : g.det ^ 2 = 1 := by rw [← sq_abs,form_det hg,one_pow]
  have he (x y) : lorentz d (a *ᵥ x) (a *ᵥ y) = lorentz d x y := by
    rw [← hg x y]
    unfold lorentz
    rw [hh,hh]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [ha,ha,mul_mul_mul_comm,← sq]
    have e : (f j.castSucc)^2 = 1 := by unfold f; split <;> simp [hs]
    rw [e,one_mul]
  have hm : a ∈ motions d := by
    refine ⟨?_,he,?_⟩
    · rw [show a = diagonal f * g from rfl,det_mul,det_diagonal]
      simpa [f,← sq] using hs
    · let y : Ix d → ℝ := Fin.snoc (α := fun _ => ℝ)
        (fun j => if j = Fin.last d then 1 else 0) 1
      have hy : future d y := by simp [future,lorentz,y]
      exact time_orientation he hy ⟨by rw [hh]; exact hf y hy,(he y y).trans hy.2⟩
  exact ⟨⟨a,hm⟩,rfl,fun y => ⟨hh y,by change (a *ᵥ y) _ = _; simp [ha,f,hj]⟩⟩

theorem coordinate_boost (hd : 1 ≤ d) (i : Fin (d+1)) {X : ℝ} (hx : 0 < X) :
    ∃ a : motions d, ∀ y : Ix d → ℝ,
      (a.val *ᵥ y) (last d) = (X^2*(y (last d)-y i.castSucc)+(y (last d)+y i.castSucc))/(2*X) ∧
      (a.val *ᵥ y) (axis d) = if i = Fin.last d then
        (X^2*(y (last d)-y i.castSucc)-(y (last d)+y i.castSucc))/(2*X) else -y (axis d) := by
  let x : Sphere d := ⟨EuclideanSpace.single i 1,by simp [EuclideanSpace.single]⟩
  obtain ⟨g,hg,h⟩ := sphere_boost x hx
  have dot (y : Ix d → ℝ) : ∑ l : Fin (d+1), y l.castSucc * x.val l = y i.castSucc := by
    simp [x,EuclideanSpace.single,PiLp.single_apply,mul_ite]
  have htime (y) : (g *ᵥ y) (last d) =
      (X^2*(y (last d)-y i.castSucc)+(y (last d)+y i.castSucc))/(2*X) := by
    rw [(h y).1,dot]; ring
  have hf (y) (hy : future d y) : 0 < (g *ᵥ y) (last d) := by
    rw [htime]
    apply div_pos _ (by positivity)
    obtain ⟨hl,hu⟩ := abs_le.mp (future_bound hy i.castSucc)
    rcases hu.eq_or_lt with he|he
    · rw [he,sub_self,mul_zero,zero_add]; exact add_pos hy.1 hy.1
    · exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) (sub_pos.mpr he)) (by linarith)
  obtain ⟨a,_,ha⟩ := orient_axis hd hg hf
  refine ⟨a,fun y => ⟨(ha y).1.trans (htime y),?_⟩⟩
  rw [(ha y).2,(h y).2,dot]
  by_cases hi : i = Fin.last d
  · subst i
    simp [x,EuclideanSpace.single]
    field_simp
    ring
  · simp [x,EuclideanSpace.single,hi,Ne.symm hi]

end SharpDistanceProfilesRationalPointsSpheres
