/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.AxisBoost

/-!
# Reflections carrying a given direction to the south pole

At the south pole the reflecting vector vanishes. Using the identity
there gives a single formula for all matrix entries.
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

theorem mirror_matrix (x : Sphere d) :
    let u := Fin.snoc (α := fun _ => ℝ)
      (fun i => x.val i + if i = Fin.last d then 1 else 0) 0
    let c := -(1 + x.val (Fin.last d))
    ∃ g : Mat d, (∀ y, g *ᵥ y = y - (lorentz d y u / c) • u) ∧
      (∀ y z, lorentz d (g *ᵥ y) (g *ᵥ z) = lorentz d y z) ∧
      ∀ y, (g *ᵥ y) (last d) = y (last d) ∧
        (g *ᵥ y) (axis d) = -∑ i : Fin (d+1), y i.castSucc * x.val i := by
  intro u c
  have dot (y) : lorentz d y u = -(∑ i : Fin (d+1), y i.castSucc * x.val i) - y (axis d) := by
    simp [lorentz,u,mul_add,mul_ite,Finset.sum_add_distrib,sub_eq_add_neg,add_comm]
  have hu : lorentz d u u = 2*c := by
    rw [dot]
    have hx := unit_sum x
    simp only [sq] at hx
    simp [u,add_mul,Finset.sum_add_distrib,ite_mul,hx,c]
    ring
  have h : ∃ g : Mat d, (∀ y, g *ᵥ y = y - (lorentz d y u / c) • u) ∧
      ∀ y z, lorentz d (g *ᵥ y) (g *ᵥ z) = lorentz d y z := by
    by_cases hc : c = 0
    · exact ⟨1,by simp [hc],by simp⟩
    obtain ⟨g,hg,he⟩ := line_reflection hc hu
    refine ⟨-g,fun y => ?_,fun y z => ?_⟩
    · rw [neg_mulVec,hg,neg_sub]
    · rw [neg_mulVec,neg_mulVec,← he y z]
      simp [lorentz]
  obtain ⟨g,hg,he⟩ := h
  refine ⟨g,hg,he,fun y => ?_⟩
  rw [hg,Pi.sub_apply,Pi.smul_apply,Pi.sub_apply,Pi.smul_apply]
  constructor
  · simp [u]
  · change y (axis d) - lorentz d y u / c * u (axis d) = _
    have ha : u (axis d) = -c := by simp [u,c,add_comm]
    rw [ha,mul_neg]
    by_cases hc : c = 0
    · have hz : ∑ i : Fin (d+1), (u i.castSucc)^2 = 0 := by
        simpa [lorentz,show u (last d) = 0 by simp [u],hc,sq] using hu
      have hf : ∀ i : Fin (d+1), u i.castSucc = 0 := by
        intro i
        have hl := Finset.single_le_sum (f := fun i : Fin (d+1) => (u i.castSucc)^2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        nlinarith
      have hzero : lorentz d y u = 0 := by simp [lorentz,hf,show u (last d) = 0 by simp [u]]
      rw [hzero,zero_div,zero_mul,neg_zero,sub_zero]
      linarith [dot y]
    rw [div_mul_cancel₀ _ hc,dot]
    ring
end SharpDistanceProfilesRationalPointsSpheres
