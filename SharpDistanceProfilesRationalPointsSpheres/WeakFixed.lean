/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.WeakLimit

/-!
# Invariance of weak limits

An asymptotically trivial conjugate acts trivially in the limit.
The argument tests against a single vector at a time.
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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (P : G d → E →ₗᵢ[ℝ] E) (ho : ∀ v, P 1 v = v)
    (hmul : ∀ g h v, P (g*h) v = P g (P h v))
    (hcont : ∀ v, Continuous (fun g => P g v))
include ho hmul in
theorem move_inner (x y : E) (g : G d) : ⟪P g x,y⟫ = ⟪x,P g⁻¹ y⟫ := by
  have h := (P g).inner_map_map x (P g⁻¹ y)
  rwa [← hmul,mul_inv_cancel,ho] at h

include ho hmul hcont in
theorem weak_fixed (v w : E) (a c : ℝ → G d) (g : G d)
    {l : Filter ℝ} [l.NeBot] (hc : Tendsto c l (𝓝 1))
    (hg : ∀ᶠ t in l, g*a t = a t*c t)
    (hw : ∀ x : E, Tendsto (fun t => ⟪P (a t) v,x⟫) l (𝓝 ⟪w,x⟫)) :
    P g w = w := by
  have hz (x : E) : ⟪P g w,x⟫ = ⟪w,x⟫ := by
    rw [move_inner P ho hmul]
    have he := ((hcont v).tendsto _).comp hc
    rw [ho] at he
    have hm := ((he.sub (tendsto_const_nhds (x := v))).norm.mul_const ‖x‖)
    simp only [sub_self,norm_zero,zero_mul] at hm
    have hl := ((hw (P g⁻¹ x)).sub (hw x)).abs
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    apply le_antisymm _ (abs_nonneg _)
    apply le_of_tendsto_of_tendsto hl hm
    filter_upwards [hg] with t ht
    simp only [Function.comp_apply]
    rw [← move_inner P ho hmul,← hmul,ht,hmul (a t),← inner_sub_left,← map_sub]
    simpa only [LinearIsometry.norm_map] using
      abs_real_inner_le_norm (P (a t) (P (c t) v - v)) x
  exact ext_inner_right ℝ hz

end SharpDistanceProfilesRationalPointsSpheres
