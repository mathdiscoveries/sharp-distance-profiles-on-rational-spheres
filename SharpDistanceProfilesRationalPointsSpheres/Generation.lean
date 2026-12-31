/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.MatchReflection
public import SharpDistanceProfilesRationalPointsSpheres.AxisDetermined

/-!
# Generation by the two translation groups and positive boosts

Reduce the columns of a motion in turn, beginning at the time column.
Each correction belongs to the proposed subgroup.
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

local notation "Q" d:max N:max => Quotient (cosetRel d N)
local notation "π₀" d:max N:max => Quotient.mk (cosetRel d N)

local notation "trn" i:max => Fin.castSucc (Fin.castSucc i)
local notation "Vec" d:max => (Ix d → ℝ)
local notation "u₊" d:max => ((e₀ d) + Pi.single (axis d) 1 : Vec d)
local notation "u₋" d:max => ((e₀ d) - Pi.single (axis d) 1 : Vec d)

variable (H : Subgroup (G d)) (R : Mat d)
    (h : ∀ x, forward (R *ᵥ x) = backward x ∧ backward (R *ᵥ x) = forward x ∧
        ∀ i : Fin d, (R *ᵥ x) (trn i) = x (trn i))
    (hs : ∀ x : Vec d, lorentz d x x < 0 →
      ∃ g ∈ H, ∃ k ∈ H, (∀ z, R *ᵥ (g.val *ᵥ z) = k.val *ᵥ (R *ᵥ z)) ∧
        R *ᵥ (g.val *ᵥ x) = -(g.val *ᵥ x))

include h hs in
theorem generate_all (g : G d) : g ∈ H := by
  have he (y : Vec d) (hy : y (axis d) = 0) : R *ᵥ y = y := by
    have h₀ : forward y = backward y := by simp [forward,backward,hy]
    exact light_ext ((h y).1.trans h₀.symm) ((h y).2.1.trans h₀) (h y).2.2
  have ht : R *ᵥ (e₀ d) = (e₀ d) := he _ (Pi.single_eq_of_ne (Fin.castSucc_ne_last _) _)
  let v : Fin d → Vec d := fun i => Pi.single (trn i) 1
  have hv (i : Fin d) : R *ᵥ v i = v i :=
    he _ (by simp [v,Ne.symm (Fin.castSucc_ne_last _)])
  have hs' (s : Finset (Fin d)) : ∃ b ∈ H, (b*g).val *ᵥ (e₀ d) = e₀ d ∧
      ∀ i ∈ s, (b*g).val *ᵥ v i = v i := by
    induction s using Finset.induction_on with
    | empty =>
      by_cases h₀ : g.val *ᵥ (e₀ d) = e₀ d
      · exact ⟨1,H.one_mem,by rw [one_mul,h₀],by simp⟩
      obtain ⟨b,hb,hb',_⟩ := match_reflection H R h hs _ _ (g.property.2.1 _ _)
        (time_difference g h₀) ht
      exact ⟨b,hb,by rw [← motion_action,hb'],by simp⟩
    | @insert i s _ ih =>
      obtain ⟨b,hb,hb',hf⟩ := ih
      by_cases h₀ : (b*g).val *ᵥ v i = v i
      · exact ⟨b,hb,hb',fun j hj => (Finset.mem_insert.mp hj).elim (fun e => e.symm ▸ h₀) (hf j)⟩
      have ho (u : Vec d) (hu : (b*g).val *ᵥ u = u) :
          lorentz d ((b*g).val *ᵥ v i - v i) u = 0 := by
        rw [form_sub]
        exact sub_eq_zero.mpr (by simpa only [hu] using (b*g).property.2.1 (v i) u)
      have hn := spatial_negative ((time_unit _).symm.trans (ho _ hb')) (sub_ne_zero.mpr h₀)
      obtain ⟨c,hc,h₁,h₂⟩ := match_reflection H R h hs _ _ ((b*g).property.2.1 _ _) hn (hv i)
      refine ⟨c*b,H.mul_mem hc hb,?_,?_⟩
      · rw [mul_assoc,← motion_action,hb',h₂ _ ht (ho _ hb')]
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · rw [mul_assoc,← motion_action,h₁]
        · rw [mul_assoc,← motion_action,hf j hj,h₂ _ (hv j) (ho _ (hf j hj))]
  obtain ⟨b,hb,hb',hf⟩ := hs' Finset.univ
  have hi := axis_determined (b*g) hb' (fun i => hf i (Finset.mem_univ i))
  rw [show g = b⁻¹ from eq_inv_of_mul_eq_one_right hi]
  exact H.inv_mem hb

end SharpDistanceProfilesRationalPointsSpheres
