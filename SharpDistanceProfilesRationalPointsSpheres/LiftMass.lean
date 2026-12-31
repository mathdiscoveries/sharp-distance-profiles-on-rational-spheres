/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.FirstLift

/-!
# Relative masses of the divisibility classes

Use invariance under the two shears to halve the mass of a single
divisibility test on each lift. The joint test has one halving at
the first lift and two at each subsequent lift.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


theorem swap_test (i k : Fin 3) (l r : ℕ) :
    legIndicator k i r l 0 = legIndicator i k l r 0 := by
  funext v
  simp only [legIndicator_zero,and_comm]

variable {j : ℕ} (M : (primitive 2 → ℝ) →ₗ[ℝ] ℝ)
    (hinv : ∀ i k : Fin 3, i ≠ k → ∀ l r : ℕ, l ≤ j → r ≤ j → ∀ m : ℤ,
      M (legIndicator i k l r m) = M (legIndicator i k l r 0))
include hinv

theorem halve_leg (i k : Fin 3) (hik : i ≠ k) {l r : ℕ} (hl : 1 ≤ l)
    (hj : l+1 ≤ j) (hr : 1 ≤ r) (hr' : r ≤ l+1) (hb : l = 1 → r = 1) :
    2 * M (legIndicator i k (l+1) r 0) = M (legIndicator i k l r 0) := by
  have h := congrArg M (split_leg i k hl hr hr' hb)
  rw [map_add,hinv i k hik _ _ hj (hr'.trans hj) (2^(l-1)),← two_mul] at h
  exact h

theorem one_leg_mass (i k : Fin 3) (hik : i ≠ k) (l : ℕ) (hl : 1 ≤ l) (hj : l ≤ j) :
    2^(l-1) * M (legIndicator i k l 1 0) = M (legIndicator i k 1 1 0) := by
  induction l,hl using Nat.le_induction with
  | base => simp
  | succ l hl ih =>
    have he := halve_leg M hinv i k hik hl hj (r := 1) le_rfl (by omega) (fun _ => rfl)
    rw [show l+1-1 = l-1+1 by omega,pow_succ,mul_assoc,he,ih (by omega)]

theorem two_leg_mass (i k : Fin 3) (hik : i ≠ k) (l : ℕ) (hl : 2 ≤ l) (hj : l ≤ j) :
    2 * (2^(l-2))^2 * M (legIndicator i k l l 0) = M (legIndicator i k 1 1 0) := by
  induction l,hl using Nat.le_induction with
  | base =>
    rw [first_lift i k hik]
    simpa using one_leg_mass M hinv i k hik 2 (by decide) hj
  | succ l hl ih =>
    have h₁ := halve_leg M hinv i k hik (l := l) (by omega) hj
      (r := l+1) (by omega) le_rfl (by omega)
    have h₂ := halve_leg M hinv k i hik.symm (l := l) (by omega) hj
      (r := l) (by omega) (by omega) (by omega)
    rw [swap_test i k l (l+1),swap_test i k l l] at h₂
    rw [show l+1-2 = l-2+1 by omega,pow_succ]
    calc
      _ = 2 * (2^(l-2))^2 * (2 * (2 * M (legIndicator i k (l+1) (l+1) 0))) := by ring
      _ = _ := by rw [h₁,h₂,ih (by omega)]

end SharpDistanceProfilesRationalPointsSpheres
