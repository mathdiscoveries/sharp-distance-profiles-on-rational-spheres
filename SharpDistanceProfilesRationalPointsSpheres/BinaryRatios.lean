/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Plateau
public import SharpDistanceProfilesRationalPointsSpheres.PolarCoordinates

/-!
# The binary transition point

The first two pairings at a coordinate axis witness the ratio one half.
For the reverse bound only exponents zero, one and two from the occurrence
criterion are needed.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


theorem binary_half (j : ℕ) (hj : 3 ≤ j) : 1/2 ∈ ratios (legClasses j) := by
  have h : ![1,0,0,1] ∈ primitive 2 := by
    refine ⟨by decide,by decide,?_⟩
    intro n hn
    have he : (n : ℤ) ∣ 1 := hn 0
    exact Nat.eq_one_of_dvd_one (by exact_mod_cast he)
  let v : primitive 2 := ⟨_,h⟩
  have ha (w : primitive 2) (hw : ∀ i : Fin 3, w.val i.castSucc ∈ Icc (1 : ℤ) 2) :
      allowed (legClasses j) w := by
    apply legs_allowed.mpr
    intro i hi
    have h8 : (8 : ℤ) ≤ 2^j := by
      exact_mod_cast (show (8 : ℕ) ≤ 2^j from Nat.pow_le_pow_right (by decide : 0 < 2) hj)
    have hl := (hw i).1
    have hu := (hw i).2
    have := Int.le_of_dvd (show 0 < w.val i.castSucc by omega) hi
    omega
  let p := fun n => n ∈ spectrum (legClasses j) v
  have h1 : p 1 := by
    have h' : ![2,1,2,3] ∈ primitive 2 := by
      refine ⟨by decide,by decide,?_⟩
      intro n hn
      have he : (n : ℤ) ∣ 1 := hn 1
      exact Nat.eq_one_of_dvd_one (by exact_mod_cast he)
    exact ⟨by decide,⟨_,h'⟩,ha _ (by dsimp only; decide),by dsimp only [v]; decide⟩
  have h2 : p 2 := by
    have h' : ![1,2,2,3] ∈ primitive 2 := by
      refine ⟨by decide,by decide,?_⟩
      intro n hn
      have he : (n : ℤ) ∣ 1 := hn 0
      exact Nat.eq_one_of_dvd_one (by exact_mod_cast he)
    exact ⟨by decide,⟨_,h'⟩,ha _ (by dsimp only; decide),by dsimp only [v]; decide⟩
  have hc : Nat.count p 2 = Nat.count p 1 + 1 := by
    rw [Nat.count_succ,ite_eq_left h1]
  refine ⟨v,Nat.count p 1,?_⟩
  change (1 : ℝ)/2 = (Nat.nth p (Nat.count p 1) : ℝ) / Nat.nth p (Nat.count p 1 + 1)
  rw [← hc,Nat.nth_count h1,Nat.nth_count h2]
  norm_num

/-- For the gap bound use odd squares and their doubles, with two small exceptions. -/
theorem binary_interval {B : Set ℕ} (h : ∀ e u : ℕ, e ≤ 2 → 0 < u → Odd u →
    (∃ a b : ℤ, (u : ℤ) = a^2 + b^2) → 2^e * u ∈ B) (n : ℕ) (hn : 0 < n) :
    ∃ m ∈ B, n < m ∧ m ≤ 2*n := by
  have h1 (e : ℕ) (he : e ≤ 2) := h e 1 he (by decide) (by decide) ⟨1,0,by decide⟩
  by_cases hn1 : n = 1
  · exact ⟨_,h1 1 (by decide),by omega,by omega⟩
  by_cases hn4 : n < 4
  · exact ⟨_,h1 2 (by decide),by omega,by omega⟩
  by_cases hn5 : n = 4
  · exact ⟨_,h 0 5 (by decide) (by decide) (by decide) ⟨1,2,by decide⟩,by omega,by omega⟩
  have hs (k : ℕ) (ho : Odd k) (hk : 0 < k) (e : ℕ) (he : e ≤ 2) :
      2^e * k^2 ∈ B :=
    h e (k^2) he (by positivity) ho.pow ⟨k,0,by simp⟩
  by_cases hn9 : n < 9
  · exact ⟨_,hs 3 (by decide) (by decide) 0 (by decide),by omega,by omega⟩
  have he : ∃ k : ℕ, n < (2*k+3)^2 := ⟨n,by nlinarith⟩
  let k := Nat.find he
  have hu : n < (2*k+3)^2 := Nat.find_spec he
  have hk : 1 ≤ k := by
    by_contra! h0
    rw [show k = 0 by omega] at hu
    omega
  have hl : (2*k+1)^2 ≤ n := by
    have hb := Nat.find_min he (show k-1 < k by omega)
    rw [show 2*(k-1)+3 = 2*k+1 by omega] at hb
    exact le_of_not_gt hb
  rcases lt_or_ge n (2*(2*k+1)^2) with hn'|hn'
  · refine ⟨_,hs (2*k+1) ⟨k,rfl⟩ (by omega) 1 (by decide),hn',?_⟩
    simpa using Nat.mul_le_mul_left 2 hl
  · refine ⟨_,hs (2*k+3) ⟨k+1,by omega⟩ (by omega) 0 (by decide),by simpa using hu,?_⟩
    have hle := Nat.pow_le_pow_left (show 2*k+3 ≤ 2*(2*k+1) by omega) 2
    rw [mul_pow] at hle
    norm_num
    omega

theorem binary_threshold (j : ℕ) (hj : 3 ≤ j)
    (h : ∀ v : primitive 2, ∀ e u : ℕ, e ≤ 2 → 0 < u → Odd u →
      (∃ a b : ℤ, (u : ℤ) = a^2 + b^2) → 2^e * u ∈ spectrum (legClasses j) v) :
    IsLeast (ratios (legClasses j)) (1/2) := by
  refine ⟨binary_half j hj,?_⟩
  rintro _ ⟨v,k,rfl⟩
  let p := fun n => n ∈ spectrum (legClasses j) v
  have hi : (Set.ofPred p).Infinite := spectrum_infinite (by decide) (show 1 ≤ 2^j from Nat.one_le_iff_ne_zero.mpr (by positivity))
    (binary_nonempty j hj) v
  have hp (i : ℕ) : 0 < Nat.nth p i :=
    (show Nat.nth p i ∈ spectrum (legClasses j) v from Nat.nth_mem_of_infinite hi i).1
  obtain ⟨m,hm,hl,hu⟩ := binary_interval (h v) _ (hp k)
  have hle := ((Nat.nth_add_one_le_iff hi hm).mpr hl).trans hu
  apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (Nat.cast_pos.mpr (hp (k+1)))).mpr
  rw [one_mul,mul_comm]
  exact_mod_cast hle

end SharpDistanceProfilesRationalPointsSpheres
