/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Unimodular
public import SharpDistanceProfilesRationalPointsSpheres.Representatives
public import SharpDistanceProfilesRationalPointsSpheres.LiftCompare
public import SharpDistanceProfilesRationalPointsSpheres.Normalizer

/-!
# An invariant measure on the space of congruence cosets

Restrict Haar measure to the Borel representatives. Comparison of
injective lifts proves both invariance and a bound for covered sets.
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

theorem quotient_measure (hd : 1 ≤ d) (N : ℕ) (μ : Measure (G d)) [μ.IsHaarMeasure] :
    ∃ ν : Measure (Q d N), 0 < ν univ ∧
      (∀ a : G d, ∀ E : Set (Q d N), MeasurableSet E →
        MeasurableSet (pullEvent a E) ∧ ν (pullEvent a E) = ν E) ∧
      ∀ E : Set (Q d N), MeasurableSet E → ∀ T : Set (G d), MeasurableSet T →
        E ⊆ (π₀ d N) '' T → ν E ≤ μ T := by
  have := motion_unimodular hd μ
  let p := π₀ d N
  have hp : Measurable p := fun _ he => measurableSet_quotient.mp he
  obtain ⟨F,hF,hi,hc⟩ := representatives d N
  let ν := (μ.restrict F).map p
  have app {E : Set (Q d N)} (h : MeasurableSet E) : ν E = μ (p ⁻¹' E ∩ F) := by
    unfold ν
    rw [Measure.map_apply hp h,Measure.restrict_apply (hp h)]
  refine ⟨ν,?_,?_,?_⟩
  · rw [app MeasurableSet.univ,preimage_univ,univ_inter]
    obtain ⟨U,ho,hu,hj⟩ := local_coset d N 1
    exact lt_of_lt_of_le (ho.measure_pos μ ⟨_,hu⟩)
      (lift_compare μ ho.measurableSet hF hj (by rw [hc]; exact subset_univ _))
  · intro a E he
    have heq : p ⁻¹' pullEvent a E = (a * ·) ⁻¹' (p ⁻¹' E) :=
      Set.ext fun x => left_pull a x E
    have hm : MeasurableSet (pullEvent a E) := measurableSet_quotient.mpr
      (show MeasurableSet (p ⁻¹' pullEvent a E) from heq.symm ▸ measurable_const_mul a (hp he))
    refine ⟨hm,?_⟩
    rw [app hm,app he,← measure_preimage_mul μ a (p ⁻¹' E ∩ F)]
    let S := p ⁻¹' pullEvent a E ∩ F
    let T := (a * ·) ⁻¹' (p ⁻¹' E ∩ F)
    have hs : MeasurableSet S := (hp hm).inter hF
    have ht : MeasurableSet T := measurable_const_mul a ((hp he).inter hF)
    have hs' : InjOn p S := hi.mono inter_subset_right
    have ht' : InjOn p T := by
      intro x hx y hy e
      apply (mul_left_cancel (a := a))
      exact hi hx.2 hy.2 (quotient_equal.mpr (by
        rw [_root_.mul_inv_rev,mul_assoc,inv_mul_cancel_left]
        exact quotient_equal.mp e))
    have eq : p '' S = p '' T := by
      apply Subset.antisymm
      · rintro _ ⟨x,hx,rfl⟩
        obtain ⟨z,hz,ez⟩ := (show p (a*x) ∈ p '' F by rw [show p '' F = univ from hc]; trivial)
        change p z = p (a*x) at ez
        refine ⟨a⁻¹*z,?_,quotient_equal.mpr ?_⟩
        · change a*(a⁻¹*z) ∈ p ⁻¹' E ∩ F
          rw [mul_inv_cancel_left]
          exact ⟨mem_preimage.mpr (ez.symm ▸ (show p (a*x) ∈ E from (left_pull a x E).mp hx.1)),hz⟩
        · rw [_root_.mul_inv_rev,inv_inv,mul_assoc]
          exact quotient_equal.mp ez
      · rintro _ ⟨x,hx,rfl⟩
        obtain ⟨z,hz,ez⟩ := (show p x ∈ p '' F by rw [show p '' F = univ from hc]; trivial)
        change p z = p x at ez
        exact ⟨z,⟨mem_preimage.mpr (ez.symm ▸ (left_pull a x E).mpr hx.1),hz⟩,ez⟩
    exact le_antisymm (lift_compare μ hs ht hs' eq.subset)
      (lift_compare μ ht hs ht' eq.symm.subset)
  · intro E he T ht hc'
    rw [app he]
    apply lift_compare μ ((hp he).inter hF) ht (hi.mono inter_subset_right)
    rintro _ ⟨x,hx,rfl⟩
    exact hc' hx.1
end SharpDistanceProfilesRationalPointsSpheres
