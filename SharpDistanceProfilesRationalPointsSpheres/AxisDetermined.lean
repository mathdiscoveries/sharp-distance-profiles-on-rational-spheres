/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.BasisSign

/-!
# Determination by all columns except the axis

The last sign in the orthogonal basis argument is fixed by the
determinant-one condition.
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

theorem axis_determined (g : G d) (ht : g.val *ᵥ (e₀ d) = e₀ d)
    (hf : ∀ i : Fin d, g.val *ᵥ Pi.single (trn i) 1 = Pi.single (trn i) 1) :
    g = 1 := by
  let w : Vec d := Pi.single (axis d) 1
  let z := g.val *ᵥ w
  have hz : z (last d) = 0 := by
    rw [← time_unit z,← ht]
    unfold z
    rw [g.property.2.1,time_unit]
    exact Pi.single_eq_of_ne (Fin.castSucc_ne_last _).symm _
  have hx (i : Fin d) : z (trn i) = 0 := by
    have he (y : Vec d) : lorentz d y (Pi.single (trn i) 1) = -y (trn i) := by
      simp [lorentz,Pi.single_apply,Ne.symm (Fin.castSucc_ne_last _)]
    apply neg_injective
    rw [← he,← hf i]
    unfold z
    rw [g.property.2.1,he]
    simp [w,Fin.castSucc_ne_last]
  let u := fun j : Ix d => if j = axis d then z (axis d) else 1
  have hg : g.val = diagonal u := by
    ext i j
    have e (k : Ix d) (hk : k ≠ axis d)
        (h : g.val *ᵥ Pi.single k 1 = Pi.single k 1) :
        g.val i k = diagonal u i k := by
      by_cases hi : i = k
      · subst i; simpa [u,hk] using congrFun h k
      · simpa [hi] using congrFun h i
    refine Fin.lastCases (e _ (Fin.castSucc_ne_last _).symm ht)
      (fun l => Fin.lastCases ?_ (fun k => e _ (by simp [Fin.castSucc_ne_last]) (hf k)) l) j
    change g.val i (axis d) = _
    have eq : g.val i (axis d) = z i := by simp [z,w]
    rw [eq,diagonal_apply]
    by_cases hi : i = axis d
    · simp [hi,u]
    rw [ite_eq_right hi]
    revert hi
    refine Fin.lastCases (fun _ => hz) (fun l => Fin.lastCases (fun h => (h rfl).elim)
      (fun k _ => hx k) l) i
  have hu := g.property.1
  rw [hg,det_diagonal] at hu
  simp [u] at hu
  apply Subtype.ext
  change g.val = 1
  rw [hg]
  simp [u,hu]

end SharpDistanceProfilesRationalPointsSpheres
