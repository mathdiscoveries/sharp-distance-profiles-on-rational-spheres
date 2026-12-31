/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.GaussianPrime

/-!
# The overlap in a split prime shell

The common part coming from both conjugate factors consists exactly
of the multiples of the rational prime. The same set accounts for
the entire shell at an inert prime.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology
local notation "GZ" => GaussianInt


theorem divisible_shell {p k : ℕ} (hp : 0 < p) (z : GZ) :
    z ∈ (if p ∣ k then normShell (k/p) else ∅).image ((p:GZ) * ·) ↔
    z ∈ normShell (p*k) ∧ (p:GZ) ∣ z := by
  by_cases h : p ∣ k
  · rw [ite_eq_left h,shell_image (p := p*p) (by positivity) (by simp [Zsqrtd.norm_natCast]),
      mul_assoc,Nat.mul_div_cancel' h]
  rw [ite_eq_right h,Finset.image_empty]
  refine iff_of_false (Finset.notMem_empty _) ?_
  rintro ⟨hz,w,rfl⟩
  rw [mem_normShell,Zsqrtd.norm_mul,Zsqrtd.norm_natCast,Nat.cast_mul,mul_assoc] at hz
  have H := mul_left_cancel₀ (by positivity : (p:ℤ) ≠ 0) hz
  exact h (by exact_mod_cast (show (p:ℤ) ∣ (k:ℤ) from ⟨_,H.symm⟩))

theorem inert_shell {p k : ℕ} (hp : p.Prime) (h : p%4 = 3) :
    (normShell (p*k)).card = if p ∣ k then (normShell (k/p)).card else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have H := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p h
  have he : normShell (p*k) =
      (if p ∣ k then normShell (k/p) else ∅).image ((p:GZ) * ·) := by
    ext z
    rw [divisible_shell hp.pos]
    refine ⟨fun hz => ⟨hz,?_⟩,And.left⟩
    have hd : (p:GZ) ∣ z * star z := by
      rw [← Zsqrtd.norm_eq_mul_conj,mem_normShell.mp hz]
      simp
    rcases H.dvd_or_dvd hd with hd|⟨w,hw⟩
    · exact hd
    exact ⟨star w,by simpa [mul_comm] using congrArg star hw⟩
  rw [he,Finset.card_image_of_injective _ (mul_right_injective₀ H.ne_zero)]
  split <;> simp

end SharpDistanceProfilesRationalPointsSpheres
