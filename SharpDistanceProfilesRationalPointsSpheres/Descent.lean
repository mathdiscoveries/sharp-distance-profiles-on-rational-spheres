/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Action
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Descent of the limiting distance

Each representative of the same coset is the other representative
times a congruence motion. This transfers every candidate in the
infimum. The quotient measurable structure reduces measurability to
a countable infimum on the group of matrices.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Ix" d:max => Fin (d+2)
local notation "Mat" d:max => Matrix (Ix d) (Ix d) ℝ
open Matrix


theorem limitAt_le (α : ℝ) (g h : motions d) {b : Mat d}
    (hb : b ∈ gamma d N) (he : h.val = g.val * b) :
    limitAt A α g ≤ limitAt A α h := by
  unfold limitAt
  refine le_iInf fun w => le_iInf fun hw => ?_
  obtain ⟨u,hu,hz⟩ := gamma_image hb w
  have ha : allowed A u := by unfold allowed; rw [hz]; exact hw
  rw [he, ← mulVec_mulVec,hu]
  exact iInf_le_of_le u (iInf_le_of_le ha le_rfl)

theorem limitAt_congr (α : ℝ) {g h : motions d}
    (he : Quotient.mk (cosetRel d N) g = Quotient.mk (cosetRel d N) h) :
    limitAt A α g = limitAt A α h := by
  have eq : (fun b => g.val * b) '' gamma d N = (fun b => h.val * b) '' gamma d N :=
    Quotient.exact he
  have hm (a : motions d) : a.val ∈ (fun b => a.val * b) '' gamma d N :=
    ⟨1,gamma_one d N,mul_one _⟩
  obtain ⟨b,hb,h₁⟩ := (show h.val ∈ (fun b => g.val * b) '' gamma d N by rw [eq]; exact hm h)
  obtain ⟨c,hc,h₂⟩ := (show g.val ∈ (fun b => h.val * b) '' gamma d N by rw [← eq]; exact hm g)
  exact le_antisymm (limitAt_le α g h hb h₁.symm) (limitAt_le α h g hc h₂.symm)

theorem limitY_mk (A : Set (Ix d → ZMod N)) (α : ℝ) (g : motions d) :
    limitY A α (Quotient.mk (cosetRel d N) g) = limitAt A α g :=
  limitAt_congr α (Quotient.out_eq _)

theorem measurable_coordinate (w : primitive d) (i : Ix d) :
    Measurable (fun g : motions d => g.val.mulVec (fun j => (w.val j : ℝ)) i) := by
  unfold Matrix.mulVec dotProduct
  exact Finset.measurable_sum _ fun j _ =>
    (Matrix.measurable_apply.comp measurable_subtype_coe).mul measurable_const

theorem measurable_cutoff {X : Type} [MeasurableSpace X] (α : ℝ)
    {U W : X → ℝ} (hu : Measurable U) (hw : Measurable W) :
    Measurable (fun x => ⨅ _ : 0 < U x ∧ α ≤ U x ∧ U x ≤ 1,
      ENNReal.ofReal (2 * Real.sqrt (W x / U x))) := by
  let E := {x | 0 < U x ∧ α ≤ U x ∧ U x ≤ 1}
  have he : MeasurableSet E := (measurableSet_lt measurable_const hu).inter
    ((measurableSet_le measurable_const hu).inter (measurableSet_le hu measurable_const))
  have hf : Measurable (fun x => ENNReal.ofReal (2 * Real.sqrt (W x / U x))) :=
    (measurable_const.mul (hw.div hu).sqrt).ennreal_ofReal
  convert (hf.piecewise he (measurable_const (a := ∞))) using 1
  funext x
  by_cases h : 0 < U x ∧ α ≤ U x ∧ U x ≤ 1 <;> simp [Set.piecewise,E,h]
  exact Classical.decPred _

theorem limitAt_measurable (A : Set (Ix d → ZMod N)) (α : ℝ) :
    Measurable (limitAt A α) := by
  unfold limitAt
  refine Measurable.iInf fun w => Measurable.iInf_Prop (allowed A w) ?_
  have hk := measurable_coordinate w (Fin.last (d+1))
  have hz := measurable_coordinate w (Fin.last d).castSucc
  exact measurable_cutoff α ((hk.add hz).div_const 2) ((hk.sub hz).div_const 2)

theorem limitY_measurable (A : Set (Ix d → ZMod N)) (α : ℝ) :
    Measurable (limitY A α) := by
  apply measurable_from_quotient.mpr
  have he : limitY A α ∘ Quotient.mk'' = limitAt A α := funext (limitY_mk A α)
  rw [he]
  exact limitAt_measurable A α

end SharpDistanceProfilesRationalPointsSpheres
