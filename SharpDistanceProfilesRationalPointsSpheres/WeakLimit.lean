/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Mautner
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Weak ultrafilter limits on bounded subsets of a Hilbert space

Banach-Alaoglu gives a functional, and the Riesz map represents
it by a vector in the same space.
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

open InnerProductSpace
theorem weak_limit (f : ℝ → E) (C : ℝ) (hf : ∀ t, ‖f t‖ ≤ C) (l : Ultrafilter ℝ) :
    ∃ w : E, ∀ x : E, Tendsto (fun t => ⟪f t,x⟫) l (𝓝 ⟪w,x⟫) := by
  let F : ℝ → WeakDual ℝ E := fun t => StrongDual.toWeakDual (toDual ℝ E (f t))
  have h := WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) C
  obtain ⟨u,_,hu⟩ := h.ultrafilter_le_nhds' (l.map F) (by
    change ∀ᶠ t in (l : Filter ℝ), (toDual ℝ E (f t)) ∈ Metric.closedBall (0 : StrongDual ℝ E) C
    exact Eventually.of_forall fun t => by simpa [Metric.mem_closedBall] using hf t)
  have ht : Tendsto F l (𝓝 u) := hu
  refine ⟨(toDual ℝ E).symm (WeakDual.toStrongDual u),fun x => ?_⟩
  rw [toDual_symm_apply]
  have he : Continuous (fun y : WeakDual ℝ E => y x) :=
    WeakBilin.eval_continuous (topDualPairing ℝ E) x
  exact (he.tendsto u).comp ht

end SharpDistanceProfilesRationalPointsSpheres
