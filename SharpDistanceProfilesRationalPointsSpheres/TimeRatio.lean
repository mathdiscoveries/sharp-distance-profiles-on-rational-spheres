/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.TranslatedLimit

/-!
# Rescaling one ray under a motion

The time factor is bounded uniformly over directions on compact
sets of motions. Rotations put every direction on the reference axis.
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

theorem time_ratio (g : G d) {y : Vec d} (hy : future d y) :
    (g.val *ᵥ y) (last d) ≤ ((d:ℝ)+2)*g.val (last d) (last d)*y (last d) := by
  calc
    _ ≤ ∑ _ : Ix d, g.val (last d) (last d)*y (last d) := by
      unfold mulVec dotProduct
      apply Finset.sum_le_sum
      intro i _
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul (motion_entries g _ _) (future_bound hy _) (abs_nonneg _)
          ((abs_nonneg _).trans (motion_entries g 0 0)))
    _ = _ := by simp [mul_assoc]

theorem time_bound (g : G d) :
    ∃ X : ℝ, 0 < X ∧ ∀ v : primitive d, htg g v ≤ X * height v := by
  refine ⟨((d:ℝ)+2)*g.val (last d) (last d)+1,?_,fun v => ?_⟩
  · have : 0 ≤ g.val (last d) (last d) := (abs_nonneg _).trans (motion_entries g 0 0)
    positivity
  exact (time_ratio g ((future_cast v.val).mpr ⟨v.property.1,v.property.2.1⟩)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (ht_pos v).le)

theorem radial_continuous : Continuous (fun g : G d => rad g) := by fun_prop

theorem radial_pos (g : G d) : 0 < rad g :=
  ((g.property.2.2 _).mpr (plus_future d)).1

theorem orbit_rotate (hd : 1 ≤ d) (g : G d) (w : primitive d) :
    ∃ k : G d, (∀ z, (k.val *ᵥ z) (last d) = z (last d)) ∧
      ∀ a : G d, htg (a*g) w = rad (a*k) * htg g w := by
  obtain ⟨K,_,hk⟩ := rotation_subgroup d
  obtain ⟨x,_,hx,hrow⟩ := rotation_image hk
  obtain ⟨k,he⟩ := image_onto hk hd x hrow ⟨_,translated_sphere g w⟩
  have ht : (u₊ d) (last d) = 1 := by simp [Ne.symm (Fin.castSucc_ne_last _)]
  have e : rayImage g w = (htg g w) • (k.val.val *ᵥ u₊ d) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Pi.smul_apply,(hk _).mp k.property,ht,smul_eq_mul,mul_one]
    rw [Pi.smul_apply,← hx,he]
    exact (mul_div_cancel₀ _ (ray_future g w).1.ne').symm
  refine ⟨k.val,(hk _).mp k.property,fun a => ?_⟩
  change ((a*g).val *ᵥ (fun i => (w.val i : ℝ))) (last d) = _
  rw [← motion_action]
  change (a.val *ᵥ rayImage g w) (last d) = _
  conv_lhs => rw [e,mulVec_smul,motion_action,Pi.smul_apply,smul_eq_mul,mul_comm]

end SharpDistanceProfilesRationalPointsSpheres
