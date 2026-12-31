/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.WeakFixed
public import SharpDistanceProfilesRationalPointsSpheres.Contraction

/-!
# Weak limits along diagonal boosts

The weak limit retains all matrix coefficients against invariant vectors.
Mautner's argument makes this characterization unique.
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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (P : G d → E →ₗᵢ[ℝ] E) (ho : ∀ v, P 1 v = v)
    (hmul : ∀ g h v, P (g*h) v = P g (P h v))
    (hcont : ∀ v, Continuous (fun g => P g v))
variable {a : ℝ → G d} (ha : ∀ T : ℝ, 0 < T → ∀ x : Vec d,
      forward ((a T).val *ᵥ x) = forward x / T ∧
      backward ((a T).val *ᵥ x) = T * backward x ∧
      ∀ i : Fin d, ((a T).val *ᵥ x) (trn i) = x (trn i))

include ho hmul hcont ha in
theorem boost_limit (hd : 1 ≤ d) (v : E) (l : Ultrafilter ℝ) (hl : (l : Filter ℝ) ≤ atTop) :
    ∃ w : E, (∀ g, P g w = w) ∧
      (∀ y : E, (∀ g, P g y = y) → ⟪w,y⟫ = ⟪v,y⟫) ∧
      ∀ x : E, Tendsto (fun t => ⟪P (a t) v,x⟫) l (𝓝 ⟪w,x⟫) := by
  obtain ⟨w,hw⟩ := weak_limit (fun t => P (a t) v) ‖v‖ (by simp) l
  refine ⟨w,?_,?_,hw⟩
  · let H : Subgroup (G d) := {
      carrier := {g | P g w = w}
      one_mem' := ho w
      mul_mem' := fun {g h} (hg : P g w = w) (hh : P h w = w) =>
        show P (g*h) w = w by rw [hmul,hh,hg]
      inv_mem' := fun {g} (hg : P g w = w) => by
        change P g⁻¹ w = w
        simpa only [hmul,hg,ho] using congrArg (fun k => P k w) (inv_mul_cancel g) }
    obtain ⟨p,hp⟩ := minus_translations d
    intro g₀
    refine mautner hp hd H (fun g => dist (P g w) w)
      ((hcont w).dist continuous_const) (fun g => dist_eq_zero) ?_ ?_ g₀
    · intro g hg h hh b
      change P g w = w at hg
      change P h w = w at hh
      rw [hmul,hh,hmul]
      simpa only [hg] using (P g).isometry.dist_eq (P b w) w
    · intro u
      refine weak_fixed P ho hmul hcont v w a (fun t => p (fun i => u i / t)) (p u) ?_ ?_ hw
      · exact (contracting_zero hp (l := atTop) (v := fun t i => u i / t)
          (fun _ => tendsto_const_nhds.div_atTop tendsto_id)).mono_left hl
      · exact (eventually_gt_atTop (0:ℝ) |>.mono fun t ht =>
          contracting_scale hp ha u ht).filter_mono hl
  · intro y hy
    apply tendsto_nhds_unique (hw y)
    refine tendsto_const_nhds.congr fun t => ?_
    rw [move_inner P ho hmul,hy]

end SharpDistanceProfilesRationalPointsSpheres
