/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.LiftMass
public import SharpDistanceProfilesRationalPointsSpheres.PairPartition

/-!
# The permitted fraction of a shear-invariant mass

Inclusion and exclusion within each parity class gives the required
fraction independently of the distribution of the odd leg.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


variable {j : ℕ} (M : (primitive 2 → ℝ) →ₗ[ℝ] ℝ)
    (hinv : ∀ i k : Fin 3, i ≠ k → ∀ l r : ℕ, l ≤ j → r ≤ j → ∀ m : ℤ,
      M (legIndicator i k l r m) = M (legIndicator i k l r 0))
include hinv

theorem pair_mass (hj : 3 ≤ j) (i k : Fin 3) (hik : i ≠ k) :
    let q : ℝ := 2^(j-2)
    M ((fun v => if allowed (legClasses j) v then (1:ℝ) else 0) * legIndicator i k 1 1 0) =
      M (legIndicator i k 1 1 0) * (1 - 1/q + 1/(2*q^2)) := by
  dsimp only
  rw [pair_subtraction (by omega : 1 ≤ j) i k hik,map_add,map_sub,map_sub]
  have h₁ := one_leg_mass M hinv i k hik j (by omega) le_rfl
  have h₂ := one_leg_mass M hinv k i hik.symm j (by omega) le_rfl
  have h₃ := two_leg_mass M hinv i k hik j (by omega) le_rfl
  rw [swap_test i k 1 1] at h₂
  rw [show j-1 = j-2+1 by omega,pow_succ] at h₁ h₂
  have hq : 0 < (2:ℝ)^(j-2) := by positivity
  generalize (2:ℝ)^(j-2) = q at hq h₁ h₂ h₃ ⊢
  field_simp
  linear_combination -q*h₁ - q*h₂ + h₃

theorem allowed_mass (hj : 3 ≤ j) :
    let q : ℝ := 2^(j-2)
    M (fun v => if allowed (legClasses j) v then (1:ℝ) else 0) =
      M 1 * (1 - 1/q + 1/(2*q^2)) := by
  let F := fun v => if allowed (legClasses j) v then (1:ℝ) else 0
  change M F = _
  rw [← mul_one F,← pair_partition,mul_add,mul_add,map_add,map_add,map_add,map_add]
  unfold F
  rw [pair_mass M hinv hj 0 1 (by decide),pair_mass M hinv hj 0 2 (by decide),
    pair_mass M hinv hj 1 2 (by decide)]
  ring

end SharpDistanceProfilesRationalPointsSpheres
