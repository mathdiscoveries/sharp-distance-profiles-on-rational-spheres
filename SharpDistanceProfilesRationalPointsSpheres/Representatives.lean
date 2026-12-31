/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.LocalCoset

/-!
# Borel representatives

Enumerate a countable cover by charts and take the first chart
meeting each fiber of the quotient map.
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

theorem representatives (d N : ℕ) :
    ∃ F : Set (G d), MeasurableSet F ∧ InjOn (π₀ d N) F ∧ (π₀ d N) '' F = univ := by
  let p := π₀ d N
  choose U ho hu hi using local_coset d N
  obtain ⟨s,hs,hc⟩ := TopologicalSpace.countable_cover_nhds
    (fun x => (ho x).mem_nhds (hu x))
  have hne : s.Nonempty := by
    have h : (1 : G d) ∈ ⋃ x ∈ s, U x := hc.symm ▸ mem_univ _
    obtain ⟨x,hx,_⟩ := mem_iUnion₂.mp h
    exact ⟨x,hx⟩
  obtain ⟨f,rfl⟩ := hs.exists_eq_range hne
  let V := fun n => p '' U (f n)
  have hm : ∀ n, MeasurableSet (V n) := fun n => measurableSet_quotient.mpr (show IsOpen (p ⁻¹' V n) from coset_open d N _ (ho _)).measurableSet
  have hp : Measurable p := fun _ he => measurableSet_quotient.mp he
  refine ⟨⋃ n, U (f n) ∩ p ⁻¹' disjointed V n,MeasurableSet.iUnion
    (fun n => (ho _).measurableSet.inter (hp (MeasurableSet.disjointed hm n))),?_,?_⟩
  · intro x hx y hy he
    obtain ⟨n,hx,hx'⟩ := mem_iUnion.mp hx
    obtain ⟨m,hy,hy'⟩ := mem_iUnion.mp hy
    change p x = p y at he
    have h : n = m := by
      by_contra hne'
      exact Set.disjoint_left.mp (disjoint_disjointed V hne') (show p x ∈ disjointed V n from hx')
        (show p x ∈ disjointed V m from he.symm ▸ (show p y ∈ disjointed V m from hy'))
    subst m
    exact hi _ hx hy he
  · apply eq_univ_of_forall
    intro q
    obtain ⟨x,rfl⟩ := Quotient.exists_rep q
    have h : x ∈ ⋃ y ∈ range f, U y := by rw [hc]; trivial
    obtain ⟨_,⟨n,rfl⟩,hn⟩ := mem_iUnion₂.mp h
    have h' : p x ∈ ⋃ k, disjointed V k := by
      rw [iUnion_disjointed]
      exact mem_iUnion.mpr ⟨n,x,hn,rfl⟩
    obtain ⟨m,hm'⟩ := mem_iUnion.mp h'
    obtain ⟨y,hy,he⟩ := disjointed_le V m hm'
    exact ⟨y,mem_iUnion.mpr ⟨m,hy,mem_preimage.mpr (he.symm ▸ hm')⟩,he⟩
end SharpDistanceProfilesRationalPointsSpheres
