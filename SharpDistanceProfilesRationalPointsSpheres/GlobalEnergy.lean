/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.ThickEnergy
public import SharpDistanceProfilesRationalPointsSpheres.ApproximatePacking

/-!
# Controlling the global second moment

Combine the compact estimate with packing, using the same large
averaging set for the compact representatives and the three motions.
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
local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1
local notation "htg" g:max v:max => rayImage g v (last d)
local notation "dirg" g:max v:max => (WithLp.toLp 2 (fun i : Fin (d+1) => rayImage g v (Fin.castSucc i) / htg g v) : Space d)
local notation "cnt" N:max v:max g:max T:max => ((Set.ncard (Set.ofPred fun w => w ∈ orbit N v ∧ htg g w ≤ T) : ℝ) / T^d)

local notation "num" N:max v:max g:max T:max => (Set.ncard (Set.ofPred fun w => w ∈ orbit N v ∧ htg g w ≤ T) : ℝ)
local notation "rad" g:max => (Subtype.val (g : G d) *ᵥ u₊ d) (last d)

local notation "ct" N:max v:max T:max q:max => num N v (Quotient.out (q : Q d N)) T
local notation "mf" N:max v:max μ:max T:max => (∫ q, ct N v T q ∂μ)

open TopologicalSpace MeasureTheory.Measure
local notation "av" V:max => (Measure.restrict (haarMeasure V) (V : Set (G d)))

local notation "osc" b:max V:max f:max q:max =>
  (∫ a, (f (b a q) - f q)^2 ∂(av V))
local notation "avg" b:max V:max f:max q:max => (∫ a, f (b a q) ∂(av V))
local notation "volRatio" U:max V:max => (Measure.real (haarMeasure U) (V : Set (G d)))

set_option maxHeartbeats 650000 in
theorem global_energy (hd : 1 ≤ d) (hN : 1 ≤ N) (μ : Measure (Quotient (cosetRel d N))) [IsProbabilityMeasure μ]
    (hi : ∀ (a : motions d) (E : Set (Quotient (cosetRel d N))),
      MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E)
    {b : G d → Q d N → Q d N} (hc : Continuous (Function.uncurry b))
    (hπ : ∀ g h : G d, b g ((π₀ d N) h) = (π₀ d N) (g*h))
    (he : ∀ g (E : Set (Q d N)), b g ⁻¹' E = pullEvent g E) :
    ∃ (U V : PositiveCompacts (G d)) (C : ℝ), ((∀ k : G d, (∀ z, (k.val *ᵥ z) (last d) = z (last d)) →
    MeasurePreserving (fun a => a*k) (av U) (av U)) ∧
    (∃ b B : ℝ, 0 < b ∧ ∀ᵐ a ∂(av U), rad a ∈ Icc b B)) ∧ ((∀ k : G d, (∀ z, (k.val *ᵥ z) (last d) = z (last d)) →
    MeasurePreserving (fun a => a*k) (av V) (av V)) ∧
    (∃ b B : ℝ, 0 < b ∧ ∀ᵐ a ∂(av V), rad a ∈ Icc b B)) ∧
    ∀ f : Q d N → ℝ, Measurable f → ∀ B : ℝ, (∀ q, |f q| ≤ B) →
      (∫ q, f q^2 ∂μ) ≤ 24*(avg b U f ((π₀ d N) 1))^2 +
        C*(∫ q, (avg b V f q - f q)^2 ∂μ) := by
  obtain ⟨K,T,x,y,z,hK,ht,hk,hpack⟩ := approximate_packing hd hN
  obtain ⟨U,_,hu,hu',_⟩ := radial_box hd (isCompact_empty (X := G d))
  let J := (K.image (fun g => g⁻¹)) ∪ ({x,y,z} : Set (G d))
  have hj : IsCompact J := (hK.image continuous_inv).union
    ((finite_singleton z).insert y |>.insert x).isCompact
  obtain ⟨V,hv,hv',hv'',_⟩ := radial_box hd (U.isCompact.union
    ((U.isCompact.prod hj).image (continuous_fst.mul continuous_snd)))
  have hsub : (U : Set (G d)) ⊆ V := fun _ h => hv (Or.inl h)
  have hsub' (g) (hg : g ∈ J) (a) (ha : a ∈ U) : a*g ∈ V :=
    hv (Or.inr ⟨(a,g),⟨ha,hg⟩,rfl⟩)
  let D := volRatio U V
  let L := 5300*D+1
  have hD : 0 ≤ D := by unfold D; positivity
  have hL : 0 < L := by unfold L; positivity
  refine ⟨U,V,8*L^2,⟨hu,hu'⟩,⟨hv',hv''⟩,?_⟩
  intro f hm B hb
  have := average_probability V
  let E := ∫ q, osc b V f q ∂μ
  have hE : 0 ≤ E := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  let I := ∫ q, f q^2 ∂μ
  have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  let δ := I/100 + 101*(4*D*E)
  have hd' : 0 ≤ δ := by unfold δ; positivity
  have hf := square_int (μ := μ) hm hb
  have hs := hpack (fun U => ∫ q in U, f q^2 ∂μ) δ hd'
    (fun _ _ _ _ h => setIntegral_mono_set hf.integrableOn
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ hh => h hh))
    (fun _ _ h _ => square_union μ hf h)
    (fun _ _ _ h h' => setIntegral_union h' h hf.integrableOn hf.integrableOn)
  have hmov : ∀ g ∈ ({x,y,z} : Set (G d)), ∀ W, MeasurableSet W →
      MeasurableSet (pullEvent g W) ∧ (∫ q in pullEvent g W, f q^2 ∂μ) ≤
      (∫ q in W, f q^2 ∂μ) + δ := by
    intro g hg W hw
    refine ⟨(hi g W hw).1,?_⟩
    rw [← he]
    have h₁ := square_move μ (action_preserves μ hi hc he g) hm hb hw
    have h₂ := motion_energy hd μ hi hc hπ he U V hm hb g (hsub' g (Or.inr hg)) hsub
    exact h₁.trans (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂
      (by norm_num))))
  specialize hs hmov
  rw [setIntegral_univ] at hs
  have ht' := thick_energy hd μ hi hc hπ he U V hm hb ht hk
    (fun g hg => hsub' g⁻¹ (Or.inl ⟨g,hg,rfl⟩))
  have hpow := (average_energy μ (av V) hc.measurable
    (action_preserves μ hi hc he) hm hb).2.2 L hL
  have aux : 0 ≤ D*E := mul_nonneg hD hE
  unfold δ I D E at hs
  unfold L D at hpow ⊢
  unfold D E at aux
  unfold I at hI
  unfold E at hE
  linarith only [hs,ht',hpow,aux,hI,hE]

end SharpDistanceProfilesRationalPointsSpheres
