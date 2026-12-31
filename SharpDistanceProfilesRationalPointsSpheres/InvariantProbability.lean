/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.QuotientMeasure
public import SharpDistanceProfilesRationalPointsSpheres.ThickBound

/-!
# Invariant probability

The uniform thick-part bound passes to the whole space by exhaustion.
Normalization gives a probability invariant under every left translation.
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
local notation "allClass" d:max N:max => (univ : Set (Ix d → ZMod N))

theorem finite_quotient (hd : 1 ≤ d) (ν : Measure (Q d N))
    (hi : ∀ a : G d, ∀ E : Set (Q d N), MeasurableSet E →
        MeasurableSet (pullEvent a E) ∧ ν (pullEvent a E) = ν E)
    (hf : ∀ r : ℝ, 0 < r → ν (rayEvent (allClass d N) {y | y (last d) < r})ᶜ < ∞) :
    ν univ < ∞ := by
  let R := 1/((d:ℝ)+2)
  have hR : 0 < R := by unfold R; positivity
  have hr : (d+2 : ℝ)*(R*R) < 1 := by
    rw [← mul_assoc,show (d+2:ℝ)*R = 1 by unfold R; field_simp,one_mul]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  let r := fun n : ℕ => 1/((n:ℝ)+1)
  let T := fun n => (rayEvent (allClass d N) {y | y (last d) < r n})ᶜ
  have hm : Monotone T := by
    intro n m hn
    apply compl_subset_compl.mpr
    rintro _ ⟨g,rfl,v,hv,he⟩
    refine ⟨g,rfl,v,hv,?_⟩
    change rayImage g v (last d) < r n
    apply lt_of_lt_of_le (show rayImage g v (last d) < r m from he)
    unfold r
    gcongr
  have hc : ⋃ n, T n = univ := by
    apply eq_univ_of_forall
    intro q
    obtain ⟨g,rfl⟩ := Quotient.exists_rep q
    obtain ⟨s,hs⟩ := ray_list g 1
    have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h : ∀ᶠ n in atTop, ∀ v ∈ s, r n < rayImage g v (last d) :=
      (s.finite_toSet.eventually_all).mpr fun v _ => ht.eventually (gt_mem_nhds (ray_future g v).1)
    obtain ⟨n,hn,hn'⟩ := (h.and (ht.eventually (gt_mem_nhds one_pos))).exists
    refine mem_iUnion.mpr ⟨n,?_⟩
    intro he
    obtain ⟨v,_,hv⟩ := (ray_event_mk _ _).mp he
    exact (hn v (hs.self_of_nhds v ((lt_trans hv hn').le))).not_ge (le_of_lt hv)
  rw [← hc,hm.measure_iUnion]
  refine lt_of_le_of_lt (iSup_le fun n => thick_bound hd ν hi hf hr hR
    (show 0 < r n by unfold r; positivity)) ?_
  exact ENNReal.mul_lt_top (by norm_num) (hf _ (by positivity))

theorem invariant_probability (d N : ℕ) (hd : 1 ≤ d) (hN : 1 ≤ N) :
    ∃ μ : Measure (Q d N), IsProbabilityMeasure μ ∧
      ∀ a : G d, ∀ E : Set (Q d N), MeasurableSet E →
        MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E := by
  let μ : Measure (G d) := Measure.haar
  obtain ⟨ν,hp,hi,hc⟩ := quotient_measure hd N μ
  have hf := finite_quotient hd ν hi (fun _ hr => thick_measure hd hN μ ν hc hr)
  refine ⟨(ν univ)⁻¹ • ν,⟨?_⟩,fun a E he => ⟨(hi a E he).1,?_⟩⟩
  · rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hp.ne' hf.ne]
  · rw [Measure.smul_apply,Measure.smul_apply,(hi a E he).2]
end SharpDistanceProfilesRationalPointsSpheres
