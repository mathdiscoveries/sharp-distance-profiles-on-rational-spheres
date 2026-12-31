/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.QuotientAction
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Left regular representation

Composition with the inverse action realizes a strongly continuous
isometric representation for any invariant probability on the quotient.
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

open scoped RealInnerProductSpace
local notation "L₂" μ:max => Lp ℝ 2 μ

theorem regular_action (μ : Measure (Quotient (cosetRel d N))) [IsProbabilityMeasure μ]
    (hi : ∀ (a : motions d) (E : Set (Quotient (cosetRel d N))),
      MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E)
    (b : G d → Q d N → Q d N) (bc : Continuous (Function.uncurry b))
    (be : ∀ g h : G d, b g ((π₀ d N) h) = (π₀ d N) (g*h))
    (bp : ∀ g (E : Set (Q d N)), b g ⁻¹' E = pullEvent g E) :
    ∃ P : G d → (L₂ μ →ₗᵢ[ℝ] L₂ μ), (∀ v, P 1 v = v) ∧
      (∀ g h v, P (g*h) v = P g (P h v)) ∧
      (∀ v, Continuous (fun g => P g v)) ∧
      ∀ g v, ⇑(P g v) =ᵐ[μ] v ∘ b g⁻¹ := by
  have hb (g : G d) : Continuous (b g) := bc.comp (continuous_const.prodMk continuous_id)
  have hm (g : G d) : MeasurePreserving (b g) μ μ := by
    refine ⟨(hb g).measurable,Measure.ext fun E hE => ?_⟩
    rw [Measure.map_apply (hb g).measurable hE,bp,(hi _ _ hE).2]
  let P := fun g : G d => Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (b g⁻¹) (hm _)
  refine ⟨P,?_,?_,?_,fun g v => Lp.coeFn_compMeasurePreserving v (hm g⁻¹)⟩
  · intro v
    have e : b (1 : G d)⁻¹ = id := by
      funext q
      induction q using Quotient.inductionOn with
      | _ x => simp [be]
    change Lp.compMeasurePreserving (b _) _ v = v
    simp only [e,Lp.compMeasurePreserving_id_apply]
  · intro g h v
    have e : b (g*h)⁻¹ = b h⁻¹ ∘ b g⁻¹ := by
      funext q
      induction q using Quotient.inductionOn with
      | _ x => simp [be,mul_assoc,_root_.mul_inv_rev]
    change Lp.compMeasurePreserving (b _) _ v = _
    simp only [e,Lp.compMeasurePreserving_comp_apply v (hm h⁻¹) (hm g⁻¹)]
    rfl
  · intro v
    let c : G d → C(Q d N,Q d N) := fun g => ⟨b g⁻¹,hb _⟩
    have hc : Continuous c := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact bc.comp (continuous_fst.inv.prodMk continuous_snd)
    exact (continuous_const (y := v)).compMeasurePreservingLp hc (fun g => hm g⁻¹) (by simp)

end SharpDistanceProfilesRationalPointsSpheres
