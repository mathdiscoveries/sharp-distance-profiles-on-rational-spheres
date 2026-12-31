/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.AlignSpace

/-!
# Decomposing real motions using the time stabilizer

For a motion g, rotate g applied to the time unit vector to the
inverse image of that vector. The square of the adjusted motion fixes it.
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


theorem time_unit (x : Ix d → ℝ) : lorentz d x (e₀ d) = x (last d) := by
  simp [lorentz,Fin.castSucc_ne_last]

theorem fixes_time (g : G d) (h : ∀ z, (g.val *ᵥ z) (last d) = z (last d)) :
    g.val *ᵥ e₀ d = e₀ d := by
  have ht := h (e₀ d)
  have he := g.property.2.1 (e₀ d) (e₀ d)
  rw [time_unit] at he
  simp only [lorentz,ht,Pi.single_eq_same,← sq] at he
  funext i
  refine Fin.lastCases ht (fun j => ?_) i
  rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last j)]
  have hh := Finset.single_le_sum (f := fun l : Fin (d+1) => (g.val *ᵥ e₀ d) l.castSucc ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith

theorem motion_action (g h : G d) (v : Ix d → ℝ) :
    g.val *ᵥ (h.val *ᵥ v) = (g*h).val *ᵥ v := mulVec_mulVec _ _ _

theorem rotation_adjustment (hd : 1 ≤ d) (g : G d) :
    ∃ k : G d, k.val *ᵥ e₀ d = e₀ d ∧ ((g*k)^2).val *ᵥ e₀ d = e₀ d := by
  let y := g.val *ᵥ e₀ d
  let z := (g⁻¹).val *ᵥ e₀ d
  have hz : g.val *ᵥ z = e₀ d := by
    unfold z
    rw [motion_action,mul_inv_cancel]
    exact one_mulVec _
  have ht : y (last d) = z (last d) := by
    rw [← time_unit y,← hz,show y = g.val *ᵥ e₀ d from rfl,g.property.2.1,form_comm,time_unit]
  have hs : ∑ l : Fin (d+1), y l.castSucc ^ 2 = ∑ l : Fin (d+1), z l.castSucc ^ 2 := by
    have hh : lorentz d y y = lorentz d z z :=
      (g.property.2.1 _ _).trans ((g⁻¹).property.2.1 _ _).symm
    simpa only [lorentz,ht,sub_right_inj,← sq] using hh
  obtain ⟨a,ha,ha'⟩ := align_space hd y
  obtain ⟨b,hb,hb'⟩ := align_space hd z
  have he : a.val *ᵥ y = b.val *ᵥ z := by
    funext i
    refine Fin.lastCases (by rw [ha,hb,ht]) (fun j => ?_) i
    rw [ha',hb',hs]
  have hi (u : Ix d → ℝ) : (b⁻¹).val *ᵥ (b.val *ᵥ u) = u := by
    rw [motion_action,inv_mul_cancel]; exact one_mulVec _
  refine ⟨b⁻¹*a,?_,?_⟩
  · rw [← motion_action,fixes_time a ha]
    simpa only [fixes_time b hb] using hi (e₀ d)
  · have hh : (b⁻¹*a).val *ᵥ e₀ d = e₀ d := by
      rw [← motion_action,fixes_time a ha]
      simpa only [fixes_time b hb] using hi (e₀ d)
    rw [sq,← motion_action,← motion_action g _ (e₀ d),hh,← motion_action,
      ← motion_action]
    change g.val *ᵥ ((b⁻¹).val *ᵥ (a.val *ᵥ y)) = _
    rw [he,hi,hz]
end SharpDistanceProfilesRationalPointsSpheres
