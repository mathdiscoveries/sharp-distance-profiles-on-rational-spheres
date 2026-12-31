/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Attainment
public import SharpDistanceProfilesRationalPointsSpheres.RayEvents

/-!
# Stability of the moving region

In the product filter of representatives approaching a fixed representative
and heights tending to infinity, membership eventually agrees with the
limiting hit test whenever every limiting hit is strict.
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

/-- The moving height and angular tests after rotation and boost. -/
def moving (α t T : ℝ) : Set (Ix d → ℝ) :=
  {y | let h := forward y + backward y / T^2
       α ≤ h ∧ h ≤ 1 ∧ 4*backward y ≤ t^2*h}

theorem moving_bound {α t T : ℝ} {y : Ix d → ℝ} (hy : future d y)
    (h : y ∈ moving α t T) : y (last d) ≤ 1+t^2/4 := by
  obtain ⟨_,hu,hw⟩ := h
  obtain ⟨_,hb,he⟩ := null_coordinates hy
  linarith [div_nonneg hb (sq_nonneg T),mul_le_mul_of_nonneg_left hu (sq_nonneg t)]

theorem moving_stable {α t : ℝ} (g : motions d) (w : primitive d)
    (hs : let y := rayImage g w
          α ≤ forward y → forward y ≤ 1 → 4 * backward y ≤ t^2 * forward y →
          α < forward y ∧ forward y < 1 ∧ 4 * backward y < t^2 * forward y) :
    ∀ᶠ p in 𝓝 g ×ˢ (atTop : Filter ℝ), rayImage p.1 w ∈ moving α t p.2 ↔
      α ≤ forward (rayImage g w) ∧ forward (rayImage g w) ≤ 1 ∧
        4 * backward (rayImage g w) ≤ t^2 * forward (rayImage g w) := by
  let l := 𝓝 g ×ˢ (atTop : Filter ℝ)
  have h (i : Ix d) : Tendsto (fun p : motions d × ℝ => rayImage p.1 w i) l
      (𝓝 (rayImage g w i)) := (ray_continuous w i).continuousAt.tendsto.comp tendsto_fst
  have hf := ((h (last d)).add (h (axis d))).div_const 2
  have hb := ((h (last d)).sub (h (axis d))).div_const 2
  have hu := hf.add (hb.div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp
    (show Tendsto (fun p : motions d × ℝ => p.2) l atTop from tendsto_snd)))
  rw [add_zero] at hu
  have h₁ := hb.const_mul 4
  have h₂ := hu.const_mul (t^2)
  by_cases he : α ≤ forward (rayImage g w) ∧ forward (rayImage g w) ≤ 1 ∧
      4 * backward (rayImage g w) ≤ t^2 * forward (rayImage g w)
  · obtain ⟨hl,hh,hr⟩ := hs he.1 he.2.1 he.2.2
    filter_upwards [hu.eventually (lt_mem_nhds hl),hu.eventually (gt_mem_nhds hh),
      h₁.eventually_lt h₂ hr] with p a b c
    exact iff_of_true ⟨a.le,b.le,c.le⟩ he
  · simp only [iff_false_intro he,iff_false]
    push Not at he
    by_cases hL : α ≤ forward (rayImage g w)
    · by_cases hU : forward (rayImage g w) ≤ 1
      · filter_upwards [h₂.eventually_lt h₁ (he hL hU)] with p hp
        exact fun hx => hp.not_ge hx.2.2
      · filter_upwards [hu.eventually (lt_mem_nhds (not_le.mp hU))] with p hp
        exact fun hx => hp.not_ge hx.2.1
    · filter_upwards [hu.eventually (gt_mem_nhds (not_le.mp hL))] with p hp
      exact fun hx => hp.not_ge hx.1

end SharpDistanceProfilesRationalPointsSpheres
