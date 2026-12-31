/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.CharacterStep
public import SharpDistanceProfilesRationalPointsSpheres.ShellSplit

/-!
# The Gaussian representation count

Induction on a prime divisor compares the shell recurrence with
the corresponding character identity, starting at the four units.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology
local notation "GZ" => GaussianInt

open ZMod

theorem shell_card (n : ℕ) (hn : 0 < n) :
    ((normShell n).card : ℝ) = 4 * ∑ m ∈ n.divisors, (χ₄ m : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 1
    · simp [h,first_shell]
    obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd h
    have hk : 0 < k := Nat.pos_of_mul_pos_left hn
    have lt : k < p*k := by nlinarith [hp.two_le]
    have h₁ := ih k lt hk
    have h₂ : ((if p ∣ k then (normShell (k/p)).card else 0 : ℕ) : ℝ) =
        4 * (if p ∣ k then ∑ m ∈ (k/p).divisors, (χ₄ m : ℝ) else 0) := by
      split
      · rename_i hd
        exact ih _ (lt_of_le_of_lt (Nat.div_le_self _ _) lt)
          (Nat.div_pos (Nat.le_of_dvd hk hd) hp.pos)
      simp
    have H := character_step hp hk
    rcases hp.eq_two_or_odd with rfl|ho
    · rw [show χ₄ (↑(2:ℕ)) = 0 by decide] at H
      rw [double_shell]
      push_cast at H
      linarith
    rcases show p%4=1 ∨ p%4=3 by omega with h|h
    · rw [χ₄_nat_one_mod_four h] at H
      have he := congrArg (Nat.cast : ℕ → ℝ) (split_shell (k := k) hp h)
      push_cast at H
      rw [Nat.cast_add,Nat.cast_add] at he
      linarith
    rw [χ₄_nat_three_mod_four h] at H
    rw [inert_shell hp h]
    push_cast at H
    linarith

end SharpDistanceProfilesRationalPointsSpheres
