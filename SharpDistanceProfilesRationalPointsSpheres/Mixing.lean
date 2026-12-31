/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.BoostLimit
public import SharpDistanceProfilesRationalPointsSpheres.InvariantConstant

/-!
# Mixing of the diagonal flow on the congruence quotient

The weak limit of an indicator is constant and its inner product
with the unit constant fixes its value. Testing against a second
indicator gives mixing of measurable events.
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

open scoped RealInnerProductSpace
local notation "L₂" μ:max => Lp ℝ 2 μ

set_option maxHeartbeats 900000 in
theorem quotient_mixing (hd : 1 ≤ d) (μ : Measure (Quotient (cosetRel d N))) [IsProbabilityMeasure μ]
    (hi : ∀ (a : motions d) (E : Set (Quotient (cosetRel d N))),
      MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E)
    {a : ℝ → G d} (ha : ∀ T : ℝ, 0 < T → ∀ x : Vec d,
      forward ((a T).val *ᵥ x) = forward x / T ∧
      backward ((a T).val *ᵥ x) = T * backward x ∧
      ∀ i : Fin d, ((a T).val *ᵥ x) (trn i) = x (trn i))
    {E F : Set (Q d N)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    Tendsto (fun t => μ.real (E ∩ pullEvent (a t) F)) atTop (𝓝 (μ.real E * μ.real F)) := by
  obtain ⟨b,bc,be,bp⟩ := quotient_action d N
  obtain ⟨P,ho,hm,hc,hv⟩ := regular_action μ hi b bc be bp
  let I := fun S : Set (Q d N) => fun hS : MeasurableSet S =>
    indicatorConstLp 2 hS (measure_ne_top μ S) (1 : ℝ)
  have hI (S) (hS : MeasurableSet S) :
      ⇑(I S hS) =ᵐ[μ] S.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have hP (S) (hS : MeasurableSet S) (g : G d) :
      P g (I S hS) = I (pullEvent g⁻¹ S) (hi g⁻¹ _ hS).1 := by
    have hb : Continuous (b g⁻¹) := bc.comp (continuous_const.prodMk continuous_id)
    have hp : MeasurePreserving (b g⁻¹) μ μ :=
      ⟨hb.measurable,Measure.ext fun U hU => by
        rw [Measure.map_apply hb.measurable hU,bp,(hi _ _ hU).2]⟩
    apply Lp.ext
    filter_upwards [hv g (I S hS),hp.quasiMeasurePreserving.ae (hI S hS),
      hI _ (hi g⁻¹ _ hS).1] with q h₁ h₂ h₃
    rw [h₁,h₃,Function.comp_apply,h₂,← bp]
    simp [Set.indicator]
  have hh (S T) (hS : MeasurableSet S) (hT : MeasurableSet T) :
      ⟪I S hS,I T hT⟫ = μ.real (S ∩ T) :=
    L2.inner_indicatorConstLp_one_indicatorConstLp_one hS hT
  let u := I univ MeasurableSet.univ
  have hu (g) : P g u = u := by
    unfold u
    rw [hP]
    have he : pullEvent g⁻¹ (univ : Set (Q d N)) = univ := by rw [← bp,preimage_univ]
    simp only [he]
  rw [tendsto_iff_ultrafilter]
  intro l hl
  obtain ⟨w,hw,hw',ht⟩ := boost_limit P ho hm hc ha hd (I E hE) l hl
  obtain ⟨c,hc'⟩ := invariant_constant hd μ b bc be w (fun g => by
    have h := hv g⁻¹ w
    rw [hw,inv_inv] at h
    exact h.symm)
  have hiw (S) (hS : MeasurableSet S) : ⟪w,I S hS⟫ = μ.real S * c := by
    rw [real_inner_comm]
    unfold I
    rw [L2.inner_indicatorConstLp_one]
    rw [integral_congr_ae (ae_restrict_of_ae hc')]
    simp
  have he := hw' u hu
  unfold u at he
  rw [hiw,hh,inter_univ,probReal_univ,one_mul] at he
  have ht' := ht (I F hF)
  rw [hiw,he,mul_comm] at ht'
  refine ht'.congr fun t => ?_
  rw [move_inner P ho hm,hP,hh,inv_inv]

end SharpDistanceProfilesRationalPointsSpheres
