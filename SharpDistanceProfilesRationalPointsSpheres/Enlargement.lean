/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Scaling

/-!
# Boosts and opposite translations in a stabilizer

Apply this argument to the distance from a vector to its image. The
outer two translations in the triple product leave that distance unchanged.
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
theorem stabilizer_enlargement (hd : 1 ≤ d) (H : Subgroup (G d))
    (f : G d → ℝ) (hc : Continuous f) (hz : ∀ g, f g = 0 ↔ g ∈ H)
    (hi : ∀ g ∈ H, ∀ h ∈ H, ∀ b, f (g*b*h) = f b)
    (hs : ∀ v, p v ∈ H) :
    (∀ T : ℝ, 0 < T → a T ∈ H) ∧ (∀ v, m v ∈ H) := by
  have hf : f 1 = 0 := (hz 1).mpr H.one_mem
  have hb (T : ℝ) (ht : 0 < T) : a T ∈ H := by
    let j : Fin d := ⟨0,hd⟩
    let L := Real.sqrt T
    have hl : 0 < L := Real.sqrt_pos.mpr ht
    have he : Tendsto (fun t : ℝ => m (Pi.single j ((L-1)/t))) atTop (𝓝 1) := by
      apply opposite_zero hm
      intro i
      by_cases hij : i = j
      · subst i
        simp only [Pi.single_eq_same]
        exact tendsto_const_nhds.div_atTop tendsto_id
      · simp [hij]
    have h₁ := (hc.tendsto _).comp (triple_limit hp hm ha j hl)
    have h₂ := (hc.tendsto _).comp he
    rw [hf] at h₂
    have hL : L^2 = T := Real.sq_sqrt ht.le
    rw [hL] at h₁
    exact (hz _).mp (tendsto_nhds_unique h₁ (h₂.congr
      (fun _ => (hi _ (hs _) _ (hs _) _).symm)))
  refine ⟨hb,fun v => ?_⟩
  have he : Tendsto (fun T : ℝ => m (fun i => v i / T)) atTop (𝓝 1) :=
    opposite_zero hm (fun _ => tendsto_const_nhds.div_atTop tendsto_id)
  have h₂ := (hc.tendsto _).comp he
  rw [hf] at h₂
  apply (hz _).mp
  refine tendsto_nhds_unique (tendsto_const_nhds (x := f (m v))) (h₂.congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simpa only [Function.comp_apply,opposite_scale hm ha v ht,mul_inv_cancel_right] using
    hi _ (hb t ht) _ (H.inv_mem (hb t ht)) (m v)

end SharpDistanceProfilesRationalPointsSpheres
