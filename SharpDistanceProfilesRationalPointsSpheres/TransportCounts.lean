/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Normalizer
public import SharpDistanceProfilesRationalPointsSpheres.EqualCounts

/-!
# Transporting the counting limit by a change of the allowed classes

If an integral motion identifies two permission tests, transport an
invariant probability by its right action. The two limit events then
agree. This uses the tail law at just one level for each test.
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
variable {B : Set (Ix d → ZMod N)}

theorem inverse_image_primitive {g : Mat d} (hg : g ∈ gamma d 1) (w : primitive d) :
    ∃ v : primitive d, g *ᵥ (fun i => (v.val i : ℝ)) = fun i => (w.val i : ℝ) := by
  obtain ⟨v,hv,_⟩ := gamma_image (gamma_adj hg) w
  exact ⟨v,by rw [← hv,mulVec_mulVec,mul_adjugate,hg.1.1,one_smul,one_mulVec]⟩

theorem translated_tail {g : Mat d} (hg : g ∈ gamma d 1)
    (hh : ∀ v w : primitive d, g *ᵥ (fun i => (v.val i : ℝ)) = (fun i => (w.val i : ℝ)) →
      (allowed A v ↔ allowed B w))
    {f : Quotient (cosetRel d N) → Quotient (cosetRel d N)}
    (he : ∀ h : motions d, f (Quotient.mk _ h) = Quotient.mk _ ⟨_,motion_comp h ⟨_,hg.1⟩⟩)
    {t : ℝ} (ht : 0 ≤ t) (α : ℝ) :
    f ⁻¹' {q | ENNReal.ofReal t < limitY A α q} =
      {q | ENNReal.ofReal t < limitY B α q} := by
  ext q
  induction q using Quotient.inductionOn with
  | _ h =>
    simp only [mem_preimage,mem_ofPred_eq,he,limitY_mk,← not_le,limit_hit ht,not_iff_not]
    have hz (v w : primitive d) (e : g *ᵥ (fun i => (v.val i : ℝ)) = (fun i => (w.val i : ℝ))) :
        rayImage ⟨_,motion_comp h ⟨_,hg.1⟩⟩ v = rayImage h w := by
      change (h.val*g) *ᵥ _ = _
      rw [← mulVec_mulVec,e]
      rfl
    constructor
    · rintro ⟨v,hv,hy⟩
      obtain ⟨w,hw,_⟩ := gamma_image hg v
      exact ⟨w,(hh v w hw).mp hv,by rwa [← hz v w hw]⟩
    · rintro ⟨w,hw,hy⟩
      obtain ⟨v,hv⟩ := inverse_image_primitive hg w
      exact ⟨v,(hh v w hv).mpr hw,by rwa [hz v w hv]⟩

theorem counts_invariant (hd : 1 ≤ d) (hN : 1 ≤ N) (μ : Measure (Quotient (cosetRel d N))) [IsProbabilityMeasure μ]
    (hi : ∀ (a : motions d) (E : Set (Quotient (cosetRel d N))),
      MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E)
    (hlaw : ∀ C : Set (Ix d → ZMod N), (∃ v, allowed C v) →
      ∀ μ : Measure (Quotient (cosetRel d N)), IsProbabilityMeasure μ →
        (∀ (a : motions d) (E : Set (Quotient (cosetRel d N))),
          MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E) →
        Tendsto (fun T => tail C 0 T (1/4)) atTop
          (𝓝 (μ.real {q | ENNReal.ofReal (1/4) < limitY C 0 q})))
    {a b : ℝ} (hA : Tendsto (scaledCount {v | allowed A v}) atTop (𝓝 a))
    (hB : Tendsto (scaledCount {v | allowed B v}) atTop (𝓝 b))
    {g : Mat d} (hg : g ∈ gamma d 1)
    (hh : ∀ v w : primitive d, g *ᵥ (fun i => (v.val i : ℝ)) = (fun i => (w.val i : ℝ)) →
      (allowed A v ↔ allowed B w)) : a = b := by
  by_cases hb : ∃ w, allowed B w
  · obtain ⟨f,hf,he⟩ := right_translate N hg
    obtain ⟨hp,hi'⟩ := translated_probability μ hi hg hf he
    obtain ⟨v,hv⟩ := inverse_image_primitive hg hb.choose
    have ha : ∃ v, allowed A v := ⟨v,(hh v _ hv).mpr hb.choose_spec⟩
    have h := hlaw A ha _ hp hi'
    rw [measureReal_def,Measure.map_apply hf
      (measurableSet_lt measurable_const (limitY_measurable A 0)),
      translated_tail hg hh he (by norm_num) 0] at h
    exact equal_counts hd hN ha hb hA hB h (hlaw B hb μ inferInstance hi)
  have eq : {v | allowed A v} = {v | allowed B v} := by
    ext v
    obtain ⟨w,hw,_⟩ := gamma_image hg v
    exact ⟨fun hv => (hb ⟨w,(hh v w hw).mp hv⟩).elim,fun hv => (hb ⟨v,hv⟩).elim⟩
  rw [eq] at hA
  exact tendsto_nhds_unique hA hB

end SharpDistanceProfilesRationalPointsSpheres
