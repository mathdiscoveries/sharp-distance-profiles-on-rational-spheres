/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.QuotientTopology
public import SharpDistanceProfilesRationalPointsSpheres.Normalizer

/-!
# Continuous left action on the quotient

The action is described directly on representatives so its preimage
agrees with the event in the probability statement.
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

open Topology
theorem quotient_action (d N : ℕ) :
    ∃ b : G d → Q d N → Q d N, Continuous (Function.uncurry b) ∧
      (∀ g h : G d, b g ((π₀ d N) h) = (π₀ d N) (g*h)) ∧
      (∀ g (E : Set (Q d N)), b g ⁻¹' E = pullEvent g E) := by
  let b := fun (g : G d) (q : Q d N) => (π₀ d N) (g*q.out)
  have he (g x : G d) : b g ((π₀ d N) x) = (π₀ d N) (g*x) := by
    apply quotient_equal.mpr
    rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact quotient_equal.mp (Quotient.out_eq _)
  refine ⟨b,?_,he,?_⟩
  · rw [← (IsOpenQuotientMap.id.prodMap (coset_map d N)).continuous_comp_iff]
    change Continuous (fun z : G d × G d => b z.1 ((π₀ d N) z.2))
    simp only [he]
    exact (coset_map d N).continuous.comp (continuous_fst.mul continuous_snd)
  · intro g E
    ext q
    induction q using Quotient.inductionOn with
    | _ x => rw [mem_preimage,he,left_pull]; rfl

end SharpDistanceProfilesRationalPointsSpheres
