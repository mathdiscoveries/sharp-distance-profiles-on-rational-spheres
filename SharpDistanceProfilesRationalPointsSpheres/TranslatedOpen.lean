/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.OrbitCounts

/-!
# Equidistribution from a translated starting point

Mix the thickened distribution on the quotient, then use the tube
inclusion to obtain a lower bound for the translated rotation average.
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

open TopologicalSpace MeasureTheory.Measure
variable {P K : Subgroup (G d)}
    (hp : ∀ g : G d, g ∈ P ↔ ∃ c : ℝ, g.val *ᵥ u₊ d = c • u₊ d)
    (hk : ∀ g : G d, g ∈ K ↔ ∀ z, (g.val *ᵥ z) (last d) = z (last d))

variable {a : ℝ → G d} (ha : ∀ T : ℝ, 0 < T → ∀ x : Vec d,
      forward ((a T).val *ᵥ x) = forward x / T ∧
      backward ((a T).val *ᵥ x) = T * backward x ∧
      ∀ i : Fin d, ((a T).val *ᵥ x) (trn i) = x (trn i))

include hp hk ha in
theorem translated_open (g₀ : G d) (hd : 1 ≤ d) (μ : Measure (Quotient (cosetRel d N))) [IsProbabilityMeasure μ]
    (hi : ∀ (a : motions d) (E : Set (Quotient (cosetRel d N))),
      MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E)
    [LocallyCompactSpace P] (κ : Measure K) [IsProbabilityMeasure κ] [κ.IsMulLeftInvariant]
    (U : Set (Q d N)) (hu : IsOpen U) (r : ℝ) (hr : r < μ.real U) :
    ∀ᶠ t in (atTop : Filter ℝ),
      r < (κ.map (fun k => (π₀ d N) (a t * (k.val⁻¹*g₀)))).real U := by
  rcases lt_or_ge r 0 with h|h
  · exact Eventually.of_forall fun t => h.trans_le measureReal_nonneg
  obtain ⟨F,hF,hrF,V,hV⟩ := rotation_tube hp ha μ U hu hr h
  have : BorelSpace P := inferInstanceAs (BorelSpace (Subtype (· ∈ P)))
  have : SecondCountableTopology P := 
    (show Topology.IsInducing (fun p : P => p.val) from ⟨rfl⟩).secondCountableTopology
  let ν : Measure P := haarMeasure V
  let ν₀ := ν.restrict (V : Set P)
  have : IsProbabilityMeasure ν₀ := ⟨by
    rw [show ν₀ = ν.restrict (V : Set P) from rfl,Measure.restrict_apply_univ]
    exact haarMeasure_self⟩
  let m := fun z : P × K => z.1.val * (z.2.val⁻¹*g₀)
  have hm : Measurable m := by unfold m; fun_prop
  let γ := (ν₀.prod κ).map m
  have : IsProbabilityMeasure γ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have := motion_unimodular hd (Measure.haar : Measure (G d))
  have hg : γ ≪ Measure.haar := by
    have h₁ : ν₀ ≪ ν := Measure.absolutelyContinuous_restrict
    have h₂ : κ ≪ κ := .rfl
    let m₀ := fun z : P × K => z.1.val * z.2.val⁻¹
    have hm₀ : Measurable m₀ := by unfold m₀; fun_prop
    have h₃ : (ν₀.prod κ).map m₀ ≪ Measure.haar := ((h₁.prod h₂).map hm₀).trans
      (product_density P K Measure.haar ν κ (rotation_factor hp hk hd))
    have h₄ := h₃.map (measurable_mul_const g₀)
    rw [Measure.map_map (measurable_mul_const g₀) hm₀, map_mul_right_eq_self] at h₄
    simpa only [γ,m,m₀,Function.comp_def,mul_assoc] using h₄
  have H := haar_mixing hd μ hi ha γ hg hF
  filter_upwards [H.eventually (lt_mem_nhds hrF),hV] with t ht hv
  apply ht.trans_le
  have he : Measurable (fun g : G d => (π₀ d N) (a t*g)) :=
    (coset_map d N).continuous.measurable.comp (measurable_const_mul _)
  have he' : Measurable (fun k : K => (π₀ d N) (a t*(k.val⁻¹*g₀))) :=
    he.comp (measurable_subtype_coe.inv.mul_const _)
  rw [measureReal_def,measureReal_def,Measure.map_apply he hF,
    Measure.map_apply he' hu.measurableSet]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  unfold γ
  rw [Measure.map_apply hm (he hF)]
  have hν : ν₀ (V : Set P) = 1 := by
    rw [show ν₀ = ν.restrict (V : Set P) from rfl,Measure.restrict_apply_self]
    exact haarMeasure_self
  refine le_trans (measure_mono_ae (t := (V : Set P) ×ˢ
    ((fun k : K => (π₀ d N) (a t*(k.val⁻¹*g₀))) ⁻¹' U)) ?_) ?_
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (show ∀ᵐ p ∂ν₀, p ∈ (V : Set P) from ae_restrict_mem V.isCompact.measurableSet)] with z hz
    exact fun hz' => ⟨hz,hv _ hz _ hz'⟩
  · rw [Measure.prod_prod,hν,one_mul]

end SharpDistanceProfilesRationalPointsSpheres
