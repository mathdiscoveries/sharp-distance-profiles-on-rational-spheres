/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.LightBoost
public import SharpDistanceProfilesRationalPointsSpheres.Opposite
public import SharpDistanceProfilesRationalPointsSpheres.Adjustment

/-!
# Products of translations approaching a boost

One transverse coordinate suffices for the limiting argument in the
Mautner phenomenon. The middle translation approaches the identity.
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

include hp hm in
theorem triple_action (j : Fin d) (x : Vec d) {L t : ℝ} (hl : 0 < L) (ht : 0 < t) :
    let e := (L-1)/t
    let y := (p (Pi.single j t) * m (Pi.single j e) * p (Pi.single j (-t/L))).val *ᵥ x
    forward y = forward x / L^2 + e / L * x (trn j) + e^2 * backward x ∧
    backward y = L^2 * backward x ∧
    ∀ i : Fin d, y (trn i) = x (trn i) + if i = j then 2 * e * L * backward x else 0 := by
  have ep (r : ℝ) (z : Vec d) :
      backward ((p (Pi.single j r)).val *ᵥ z) =
        backward z + r * (z (trn j) + forward z * r) := by
    rw [(hp _ z).2.1]
    simp [Pi.single_apply,ite_mul]
  have em (r : ℝ) (z : Vec d) :
      forward ((m (Pi.single j r)).val *ᵥ z) =
        forward z + r * (z (trn j) + backward z * r) := by
    rw [(hm _ z).2.1]
    simp [Pi.single_apply,ite_mul]
  dsimp only
  simp only [← motion_action,(hp _ _).1,(hm _ _).1,ep,em,(hp _ _).2.2,(hm _ _).2.2,
    Pi.single_eq_same]
  refine ⟨?_,?_,?_⟩
  · field_simp; ring
  · field_simp; ring
  · intro i
    by_cases hi : i = j
    · subst i; simp; field_simp; ring
    · simp [hi]

include hp hm ha in
theorem triple_limit (j : Fin d) {L : ℝ} (hl : 0 < L) :
    Tendsto (fun t : ℝ => p (Pi.single j t) * m (Pi.single j ((L-1)/t)) *
      p (Pi.single j (-t/L))) atTop (𝓝 (a (L^2))) := by
  have e : Tendsto (fun t : ℝ => (L-1)/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h := ha (L^2) (sq_pos_of_pos hl)
  apply motion_tendsto
  · intro x
    rw [(h x).1]
    have he := ((tendsto_const_nhds (x := forward x / L^2)).add
      ((e.div_const L).mul_const (x (trn j)))).add ((e.pow 2).mul_const (backward x))
    simp only [zero_div,zero_mul,add_zero,zero_pow (by decide : 2 ≠ 0)] at he
    exact he.congr' (eventually_gt_atTop (0:ℝ) |>.mono fun t ht =>
      (triple_action hp hm j x hl ht).1.symm)
  · intro x
    rw [(h x).2.1]
    exact tendsto_const_nhds.congr' (eventually_gt_atTop (0:ℝ) |>.mono fun t ht =>
      (triple_action hp hm j x hl ht).2.1.symm)
  · intro x i
    rw [(h x).2.2]
    have hi : Tendsto (fun t : ℝ => x (trn i) + if i = j then 2 * ((L-1)/t) * L * backward x else 0)
        atTop (𝓝 (x (trn i))) := by
      split_ifs
      · simpa using ((((e.const_mul 2).mul_const L).mul_const (backward x)).const_add (x (trn i)))
      · simp
    exact hi.congr' (eventually_gt_atTop (0:ℝ) |>.mono fun t ht =>
      (triple_action hp hm j x hl ht).2.2 i |>.symm)

end SharpDistanceProfilesRationalPointsSpheres
