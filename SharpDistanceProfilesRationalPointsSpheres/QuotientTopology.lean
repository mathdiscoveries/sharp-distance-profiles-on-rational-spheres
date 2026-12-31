/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Representatives
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Topology of the congruence quotient

The integral congruence subgroup is closed. A Borel transversal then
identifies the quotient measurable space with its Borel sigma algebra.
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

theorem coset_map (d N : ℕ) : IsOpenQuotientMap (π₀ d N) :=
  ⟨Quotient.mk_surjective,continuous_quot_mk,coset_open d N⟩

scoped instance quotientLocalCompact (d N : ℕ) : LocallyCompactSpace (Q d N) :=
  (coset_map d N).locallyCompactSpace

scoped instance quotientSecond (d N : ℕ) : SecondCountableTopology (Q d N) :=
  (coset_map d N).secondCountableTopology

theorem gamma_closed (d N : ℕ) : IsClosed {g : G d | g.val ∈ gamma d N} := by
  let F (i j : Ix d) := ((↑) : ℤ → ℝ) '' {z : ℤ | (z : ZMod N) = if i = j then 1 else 0}
  have hf (i j) : IsClosed (F i j) :=
    Int.isClosedEmbedding_coe_real.isClosedMap _ (isClosed_discrete _)
  have he : {g : G d | g.val ∈ gamma d N} =
      ⋂ i, ⋂ j, (fun g : G d => g.val i j) ⁻¹' F i j := by
    ext g
    simp only [mem_ofPred_eq,mem_iInter,mem_preimage,gamma,g.property,true_and,F,mem_image]
    exact forall_congr' fun i => forall_congr' fun j => exists_congr fun z =>
      by rw [and_comm]; exact and_congr_right' eq_comm
  rw [he]
  exact isClosed_iInter (fun i => isClosed_iInter fun j =>
    (hf i j).preimage (continuous_subtype_val.matrix_elem i j))

scoped instance quotientT2 (d N : ℕ) : T2Space (Q d N) := by
  rw [t2Space_iff_of_isOpenQuotientMap (coset_map d N)]
  simp only [quotient_equal]
  exact (gamma_closed d N).preimage (continuous_fst.inv.mul continuous_snd)

scoped instance quotientBorel (d N : ℕ) : BorelSpace (Q d N) := by
  have hc := (coset_map d N).continuous
  refine ⟨le_antisymm ?_ (fun s hs => measurableSet_quotient.mpr
    (show MeasurableSet ((π₀ d N) ⁻¹' s) from hc.borel_measurable.mono
      (le_of_eq BorelSpace.measurable_eq.symm) le_rfl hs))⟩
  intro E hE
  have hm := measurableSet_quotient.mp hE
  obtain ⟨F,hF,hi,hc'⟩ := representatives d N
  rw [show E = (π₀ d N) '' (F ∩ (π₀ d N) ⁻¹' E) by rw [image_inter_preimage,hc',univ_inter]]
  let : PolishSpace (Mat d) := inferInstanceAs (PolishSpace (Ix d → Ix d → ℝ))
  have : PolishSpace (G d) := (motions_closed d).polishSpace
  let : MeasurableSpace (Q d N) := borel (Q d N)
  have : BorelSpace (Q d N) := ⟨rfl⟩
  exact (hF.inter hm).image_of_continuousOn_injOn hc.continuousOn (hi.mono inter_subset_left)

end SharpDistanceProfilesRationalPointsSpheres
