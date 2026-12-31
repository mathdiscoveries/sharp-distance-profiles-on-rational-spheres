/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Enlargement

/-!
# Reducing a spacelike direction to the axis

The three factors in the reduction are chosen together with their
conjugates under exchange of the two light coordinates.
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

variable {p m : (Fin d → ℝ) → G d} {a : ℝ → G d}
    (hp : ∀ (v : Fin d → ℝ) (x : Vec d),
      forward ((p v).val *ᵥ x) = forward x ∧
      backward ((p v).val *ᵥ x) = backward x +
        (∑ i : Fin d, v i * (x (trn i) + forward x * v i)) ∧
      ∀ i : Fin d, ((p v).val *ᵥ x) (trn i) = x (trn i) + 2 * forward x * v i)
    (hm : ∀ (v : Fin d → ℝ) (x : Vec d),
      backward ((m v).val *ᵥ x) = backward x ∧
      forward ((m v).val *ᵥ x) = forward x +
        (∑ i : Fin d, v i * (x (trn i) + backward x * v i)) ∧
      ∀ i : Fin d, ((m v).val *ᵥ x) (trn i) = x (trn i) + 2 * backward x * v i)
    (ha : ∀ T : ℝ, 0 < T → ∀ x : Vec d,
      forward ((a T).val *ᵥ x) = forward x / T ∧
      backward ((a T).val *ᵥ x) = T * backward x ∧
      ∀ i : Fin d, ((a T).val *ᵥ x) (trn i) = x (trn i))

include hp hm ha in
theorem straighten (H : Subgroup (G d)) (hs : ∀ v, p v ∈ H) (ht : ∀ v, m v ∈ H)
    (hb : ∀ T : ℝ, 0 < T → a T ∈ H)
    (R : Mat d) (h : ∀ x, forward (R *ᵥ x) = backward x ∧ backward (R *ᵥ x) = forward x ∧
        ∀ i : Fin d, (R *ᵥ x) (trn i) = x (trn i))
    (x : Vec d) (hx : lorentz d x x < 0) :
    ∃ g ∈ H, ∃ k ∈ H, (∀ z, R *ᵥ (g.val *ᵥ z) = k.val *ᵥ (R *ᵥ z)) ∧
      R *ᵥ (g.val *ᵥ x) = -(g.val *ᵥ x) := by
  have hc (v : Fin d → ℝ) (z : Vec d) :
      R *ᵥ ((m v).val *ᵥ z) = (p v).val *ᵥ (R *ᵥ z) ∧
      R *ᵥ ((p v).val *ᵥ z) = (m v).val *ᵥ (R *ᵥ z) := by
    constructor <;> apply light_ext <;>
      simp only [(h _).1,(h _).2.1,(h _).2.2,(hp _ _).1,(hp _ _).2.1,(hp _ _).2.2,
        (hm _ _).1,(hm _ _).2.1,(hm _ _).2.2,implies_true]
  obtain ⟨v,hv⟩ : ∃ v, forward ((m v).val *ᵥ x) ≠ 0 := by
    by_contra! he
    have hh (v) := (hm v x).2.1.symm.trans (he v)
    have h0 : forward x = 0 := by simpa using hh 0
    have hz (i : Fin d) : x (trn i) = 0 := by
      have h₁ := hh (Pi.single i 1)
      have h₂ := hh (Pi.single i (-1))
      simp [h0,Pi.single_apply,ite_mul] at h₁ h₂
      linarith
    simp [light_form,h0,hz] at hx
  let y := (m v).val *ᵥ x
  let w := fun i : Fin d => -y (trn i) / (2 * forward y)
  let z := (p w).val *ᵥ y
  have hu : forward y ≠ 0 := hv
  have hz (i : Fin d) : z (trn i) = 0 := by
    unfold z
    rw [(hp w y).2.2]; unfold w; field_simp; ring
  have hn : lorentz d z z < 0 := by
    unfold z y
    rw [(p w).property.2.1,(m v).property.2.1]; exact hx
  rw [light_form] at hn
  simp only [hz,zero_mul,Finset.sum_const_zero,sub_zero] at hn
  have he : 0 < -forward z / backward z := by
    have hg : 0 < -forward z * backward z := by nlinarith
    exact (div_pos_iff.mpr (mul_pos_iff.mp hg))
  let T := Real.sqrt (-forward z / backward z)
  have hT := Real.sqrt_pos.mpr he
  have hT' : 0 < T := hT
  have hk : T^2 = -forward z / backward z := Real.sq_sqrt he.le
  have hW : backward z ≠ 0 := by intro hw; simp [hw] at he
  have hq : forward z / T = -(T * backward z) := by
    have hi := (eq_div_iff hW).mp hk
    apply (div_eq_iff hT'.ne').mpr
    nlinarith
  have hi := inv_pos.mpr hT'
  refine ⟨a T * (p w * m v), H.mul_mem (hb T hT') (H.mul_mem (hs w) (ht v)),
    a T⁻¹ * (m w * p v), H.mul_mem (hb _ hi) (H.mul_mem (ht w) (hs v)),?_,?_⟩
  · intro u
    have hw (q : Vec d) : R *ᵥ ((a T).val *ᵥ q) = (a T⁻¹).val *ᵥ (R *ᵥ q) := by
      apply light_ext <;> simp only [(h _).1,(h _).2.1,(h _).2.2,
        (ha _ hT' _).1,(ha _ hT' _).2.1,(ha _ hT' _).2.2,
        (ha _ hi _).1,(ha _ hi _).2.1,(ha _ hi _).2.2,implies_true] <;> field_simp
    simp only [← motion_action,hw,(hc _ _).2,(hc _ _).1]
  · simp only [← motion_action]
    change R *ᵥ ((a T).val *ᵥ z) = -((a T).val *ᵥ z)
    have hf (u : Vec d) : forward (-u) = -forward u := by simp [forward]; ring
    have hg (u : Vec d) : backward (-u) = -backward u := by simp [backward]; ring
    apply light_ext <;> simp only [Pi.neg_apply,neg_neg,neg_zero,implies_true,(h _).1,(h _).2.1,(h _).2.2,
      (ha _ hT' _).1,(ha _ hT' _).2.1,(ha _ hT' _).2.2,hz,hf,hg,hq]

end SharpDistanceProfilesRationalPointsSpheres
