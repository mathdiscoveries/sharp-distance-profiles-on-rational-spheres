/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.MotionGroup

/-!
# Transverse coordinates and light coordinates

Splitting off the last two entries puts the Lorentz form into
hyperbolic-plane coordinates and a negative Euclidean part.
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
local notation "u₊" d:max => ((e₀ d) + Pi.single (axis d) 1)
local notation "u₋" d:max => ((e₀ d) - Pi.single (axis d) 1)

theorem light_form (x y : Vec d) :
    lorentz d x y = 2*(forward x * backward y + backward x * forward y) -
      ∑ i : Fin d, x (trn i) * y (trn i) := by
  unfold lorentz forward backward
  rw [Fin.sum_univ_castSucc]
  ring

theorem light_ext {x y : Vec d} (h : forward x = forward y)
    (k : backward x = backward y) (l : ∀ i : Fin d, x (trn i) = y (trn i)) : x = y := by
  unfold forward at h
  unfold backward at k
  funext j
  exact Fin.lastCases (by linarith) (fun i => Fin.lastCases (by linarith) l i) j

theorem motion_ext {a b : G d} (h : ∀ x, a.val *ᵥ x = b.val *ᵥ x) : a = b := by
  apply Subtype.ext
  ext i j
  simpa using congrFun (h (Pi.single j 1)) i

theorem motion_tendsto {α : Type} {l : Filter α} {f : α → G d} {b : G d}
    (h : ∀ x, Tendsto (fun t => forward ((f t).val *ᵥ x)) l (𝓝 (forward (b.val *ᵥ x))))
    (k : ∀ x, Tendsto (fun t => backward ((f t).val *ᵥ x)) l (𝓝 (backward (b.val *ᵥ x))))
    (p : ∀ x, ∀ i : Fin d, Tendsto (fun t => ((f t).val *ᵥ x) (trn i)) l (𝓝 ((b.val *ᵥ x) (trn i)))) :
    Tendsto f l (𝓝 b) := by
  have hu (x : Vec d) : Tendsto (fun t => (f t).val *ᵥ x) l (𝓝 (b.val *ᵥ x)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    refine Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (p x) i) j
    · have e (y : Vec d) : y (last d) = forward y + backward y := by
        unfold forward backward; ring
      simp only [e]
      exact (h x).add (k x)
    · have e (y : Vec d) : y (axis d) = forward y - backward y := by
        unfold forward backward; ring
      simp only [e]
      exact (h x).sub (k x)
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simpa using (tendsto_pi_nhds.mp (hu (Pi.single j 1)) i)

theorem light_linear (U W : Vec d →ₗ[ℝ] ℝ) (z : Fin d → Vec d →ₗ[ℝ] ℝ) :
    ∃ M : Mat d, ∀ x, forward (M *ᵥ x) = U x ∧ backward (M *ᵥ x) = W x ∧
      ∀ i : Fin d, (M *ᵥ x) (trn i) = z i x := by
  let f : Ix d → Vec d →ₗ[ℝ] ℝ := Fin.snoc (α := fun _ => Vec d →ₗ[ℝ] ℝ)
    (Fin.snoc (α := fun _ => Vec d →ₗ[ℝ] ℝ) z (U-W)) (U+W)
  let L := LinearMap.pi f
  refine ⟨LinearMap.toMatrix' L,fun x => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  simp [forward,backward,L,f]
end SharpDistanceProfilesRationalPointsSpheres
