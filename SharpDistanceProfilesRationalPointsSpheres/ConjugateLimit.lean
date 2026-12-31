/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.ConjugateFormula

/-!
# Stability of the light stabilizer

In the product filter the group element approaches the identity
while the boost parameter grows without bound.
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

variable {P K : Subgroup (G d)}
    (hp : ∀ g : G d, g ∈ P ↔ ∃ c : ℝ, g.val *ᵥ u₊ d = c • u₊ d)
    (hk : ∀ g : G d, g ∈ K ↔ ∀ z, (g.val *ᵥ z) (last d) = z (last d))

variable {a : ℝ → G d} (ha : ∀ T : ℝ, 0 < T → ∀ x : Vec d,
      forward ((a T).val *ᵥ x) = forward x / T ∧
      backward ((a T).val *ᵥ x) = T * backward x ∧
      ∀ i : Fin d, ((a T).val *ᵥ x) (trn i) = x (trn i))

include hp ha in
theorem conjugate_limit :
    Tendsto (fun z : P × ℝ => a z.2 * z.1.val * (a z.2)⁻¹)
      (𝓝 1 ×ˢ atTop) (𝓝 1) := by
  let L : Filter (P × ℝ) := 𝓝 1 ×ˢ atTop
  let y (x : Vec d) (s : ℝ) := x - forward x • u₊ d + ((s-1)*backward x) • u₋ d
  have ht : Tendsto (fun z : P × ℝ => (z.1,z.2⁻¹)) L (𝓝 (1,0)) :=
    tendsto_fst.prodMk_nhds (tendsto_inv_atTop_zero.comp tendsto_snd)
  have he : ∀ᶠ z : P × ℝ in L, 0 < z.2 := tendsto_snd.eventually (eventually_gt_atTop 0)
  have ho' (x : Vec d) : (1 : G d).val *ᵥ x = x := one_mulVec _
  apply motion_tendsto
  · intro x
    let f (z : P × ℝ) := forward (z.1.val.val *ᵥ y x z.2) * z.2 +
      forward x * forward (z.1.val.val *ᵥ u₊ d)
    have h : Continuous f := by unfold f y forward; fun_prop
    have e : forward ((1 : G d).val *ᵥ x) = f (1,0) := by
      simp [f,ho',(plus_coordinates d).1]
    rw [e]
    exact ((h.tendsto _).comp ht).congr' (he.mono fun z hz =>
      (conjugate_formula hp ha z.1 x hz).1.symm)
  · intro x
    let f (z : P × ℝ) := backward (z.1.val.val *ᵥ u₋ d) * backward x
    have h : Continuous f := by unfold f backward; fun_prop
    have e : backward ((1 : G d).val *ᵥ x) = f (1,0) := by
      simp [f,ho',(minus_coordinates d).2.1]
    rw [e]
    exact ((h.tendsto _).comp ht).congr' (he.mono fun z hz =>
      (conjugate_formula hp ha z.1 x hz).2.1.symm)
  · intro x i
    let f (z : P × ℝ) := (z.1.val.val *ᵥ y x z.2) (trn i)
    have h : Continuous f := by unfold f y; fun_prop
    have e : ((1 : G d).val *ᵥ x) (trn i) = f (1,0) := by
      simp [f,ho',y,(minus_coordinates d).2.2]
    rw [e]
    exact ((h.tendsto _).comp ht).congr' (he.mono fun z hz =>
      ((conjugate_formula hp ha z.1 x hz).2.2 i).symm)

end SharpDistanceProfilesRationalPointsSpheres
