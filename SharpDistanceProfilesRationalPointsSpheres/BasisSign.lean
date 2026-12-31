/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.TimeBox
public import SharpDistanceProfilesRationalPointsSpheres.Adjustment

/-!
# Signs of squared lengths in the basis reduction

Once the time vector is fixed, all subsequent differences lie in
the negative definite spatial plane.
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

theorem spatial_negative {x : Vec d} (ht : x (last d) = 0) (hx : x ≠ 0) :
    lorentz d x x < 0 := by
  contrapose! hx
  have hq : ∑ i : Fin (d+1), x i.castSucc ^ 2 ≤ 0 := by
    simpa [lorentz,ht,← sq] using hx
  funext i
  refine Fin.lastCases ht (fun j => ?_) i
  have hh := Finset.single_le_sum (f := fun l : Fin (d+1) => x l.castSucc ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  exact sq_eq_zero_iff.mp (le_antisymm (hh.trans hq) (sq_nonneg _))

theorem time_difference (g : G d) (hne : g.val *ᵥ (e₀ d) ≠ e₀ d) :
    lorentz d (g.val *ᵥ (e₀ d) - e₀ d) (g.val *ᵥ (e₀ d) - e₀ d) < 0 := by
  let x := g.val *ᵥ (e₀ d)
  have he : lorentz d x x = 1 := by
    unfold x
    rw [g.property.2.1,time_unit,Pi.single_eq_same]
  have hp : 0 ≤ x (last d) := by
    have h := (abs_nonneg _).trans (motion_entries g (last d) (last d))
    simpa [x] using h
  have h₁ : 1 < x (last d) := by
    by_contra! ha
    have hs : 0 < ∑ i : Fin (d+1), x i.castSucc ^ 2 := by
      by_contra! h
      apply hne
      change x = e₀ d
      have hx : x (last d) = 1 := by
        simp only [lorentz,← sq] at he
        nlinarith [Finset.sum_nonneg (s := Finset.univ) (f := fun i : Fin (d+1) => x i.castSucc ^ 2) (fun _ _ => sq_nonneg _)]
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hx
      rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last j)]
      have hh := Finset.single_le_sum (f := fun l : Fin (d+1) => x l.castSucc ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      nlinarith
    simp only [lorentz,← sq] at he
    nlinarith
  change lorentz d (x - e₀ d) (x - e₀ d) < 0
  rw [form_sub,form_comm x,form_sub,he,form_comm (e₀ d) x,time_unit,
    form_comm (e₀ d),form_sub,time_unit,time_unit,Pi.single_eq_same]
  linarith

end SharpDistanceProfilesRationalPointsSpheres
