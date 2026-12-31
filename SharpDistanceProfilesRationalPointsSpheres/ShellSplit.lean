/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.ShellOverlap

/-!
# Shell recurrence at two and at split primes

At two, the conjugate factors generate the same principal ideal.
At split primes both images contribute and their intersection is subtracted.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology
local notation "GZ" => GaussianInt


theorem double_shell (k : ℕ) : (normShell (2*k)).card = (normShell k).card := by
  let a : GZ := ⟨1,1⟩
  have h : a.norm = (↑(2:ℕ) : ℤ) := by decide
  have ha : a ∣ star a := ⟨⟨0,-1⟩, by decide⟩
  have e : normShell (2*k) = (normShell k).image (a * ·) := by
    ext z
    rw [shell_image (p := 2) (by decide) h]
    exact ⟨fun hz => ⟨hz,(conjugate_choice Nat.prime_two h hz).elim id (ha.trans ·)⟩,And.left⟩
  rw [e,Finset.card_image_of_injective _ (mul_right_injective₀ (norm_prime Nat.prime_two h).ne_zero)]

theorem split_shell {p k : ℕ} (hp : p.Prime) (h : p%4 = 1) :
    (normShell (p*k)).card + (if p ∣ k then (normShell (k/p)).card else 0) =
      (normShell k).card + (normShell k).card := by
  obtain ⟨a,ha,hd⟩ := split_factor hp h
  have hb : (star a).norm = p := by simpa using ha
  have H := norm_prime hp ha
  let S := (normShell k).image (a * ·)
  let T := (normShell k).image (star a * ·)
  have hu : S ∪ T = normShell (p*k) := by
    ext z
    rw [Finset.mem_union,shell_image hp.pos ha,shell_image hp.pos hb,← and_or_left]
    exact and_iff_left_of_imp (conjugate_choice hp ha)
  have hi : S ∩ T = (if p ∣ k then normShell (k/p) else ∅).image ((p:GZ) * ·) := by
    ext z
    rw [Finset.mem_inter,shell_image hp.pos ha,shell_image hp.pos hb,divisible_shell hp.pos]
    have he : (p:GZ) = a * star a := by rw [← Zsqrtd.norm_eq_mul_conj,ha]; simp
    rw [he]
    constructor
    · rintro ⟨⟨hz,ha'⟩,_,w,rfl⟩
      obtain ⟨u,hu'⟩ := (H.dvd_or_dvd ha').resolve_left hd
      exact ⟨hz,u,by rw [hu']; ring⟩
    rintro ⟨hz,u,rfl⟩
    exact ⟨⟨hz,dvd_mul_of_dvd_left (dvd_mul_right _ _) _⟩,
      hz,dvd_mul_of_dvd_left (dvd_mul_left _ _) _⟩
  have hc := Finset.card_union_add_card_inter S T
  rw [hu,hi,Finset.card_image_of_injective _ (mul_right_injective₀
    (by rw [show (p:GZ) = a * star a by rw [← Zsqrtd.norm_eq_mul_conj,ha]; simp]
        exact mul_ne_zero H.ne_zero (norm_prime hp hb).ne_zero))] at hc
  unfold S T at hc
  rw [Finset.card_image_of_injective _ (mul_right_injective₀ H.ne_zero),
    Finset.card_image_of_injective _ (mul_right_injective₀ (norm_prime hp hb).ne_zero)] at hc
  split <;> rename_i e <;> simpa [e] using hc

end SharpDistanceProfilesRationalPointsSpheres
