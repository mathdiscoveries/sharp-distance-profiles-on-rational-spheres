/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Spectra

/-!
# Overlap of the radial intervals

Any set containing the positive-index values of a quadratic with natural
coefficients and positive leading coefficient meets every sufficiently
large fixed-fraction window. Applied to the pairing spectrum, this gives
a ray contained in the radial set uniformly in the window fraction.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

theorem quadratic_window {B : Set ℕ} {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1)
    (h : ∃ a b c : ℕ, 0 < a ∧ ∀ n : ℕ, 0 < n → a*n^2 + b*n + c ∈ B) :
    ∃ X₀ : ℝ, 0 ≤ X₀ ∧ ∀ X ≥ X₀, ∃ k ∈ B, ρ * X ≤ (k : ℝ) ∧ (k : ℝ) ≤ X := by
  obtain ⟨a,b,c,ha,hq⟩ := h
  let P := fun n : ℕ => a*n^2 + b*n + c
  have hρ₀ := hρ.1
  have hρ₁ := hρ.2
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  obtain ⟨K,hK⟩ := exists_nat_gt ((3*a + (b : ℝ)) / ((1-ρ)*a))
  have hd := (div_lt_iff₀ (mul_pos (sub_pos.mpr hρ₁) ha')).mp hK
  have step (n : ℕ) (hn : K < n) : ρ * (P (n+1) : ℝ) ≤ P n := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hk' : (K : ℝ) ≤ n := by exact_mod_cast hn.le
    have e : 3*a + (b : ℝ) ≤ n * ((1-ρ)*a) :=
      hd.le.trans (mul_le_mul_of_nonneg_right hk' (by positivity))
    have e' := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) n)
    have eb : (a : ℝ) + b ≤ (a+b : ℝ)*n := le_mul_of_one_le_right (by positivity) hn'
    have ex : ρ * (2*a*n + a + (b : ℝ)) ≤ 2*a*n + a + (b : ℝ) :=
      mul_le_of_le_one_left (by positivity) hρ₁.le
    have ey := mul_nonneg (sub_nonneg.mpr hρ₁.le)
      (show (0 : ℝ) ≤ b * (n : ℝ) + c by positivity)
    dsimp [P]
    push_cast
    linarith
  refine ⟨P (K+1),Nat.cast_nonneg _,?_⟩
  intro X hX
  have hex : ∃ m : ℕ, X < (P (K+1+m) : ℝ) := by
    obtain ⟨m,hm⟩ := exists_nat_gt X
    refine ⟨m,hm.trans_le ?_⟩
    have ht : (K+1+m)^2 ≤ a*(K+1+m)^2 := Nat.le_mul_of_pos_left _ ha
    exact_mod_cast (show m ≤ P (K+1+m) by dsimp [P]; nlinarith)
  generalize he : Nat.find hex = l
  have hu := Nat.find_spec hex
  rw [he] at hu
  cases l with
  | zero => exact False.elim (not_lt.mpr hX hu)
  | succ m =>
    have he' := Nat.find_min hex (show m < Nat.find hex by omega)
    refine ⟨P (K+1+m),hq _ (by omega),?_,le_of_not_gt he'⟩
    exact (mul_le_mul_of_nonneg_left hu.le hρ₀).trans (step (K+1+m) (by omega))

theorem radial_ray (hd : 1 ≤ d) (hN : 1 ≤ N)
    (ha : ∃ w, allowed A w) (v : primitive d) {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ β ∈ Icc 0 ρ, Ici R ⊆ radial (spectrum A v) β := by
  obtain ⟨X,hX,h⟩ := quadratic_window hρ (spectrum_quadratic hd hN ha v)
  refine ⟨Real.sqrt (2*X),Real.sqrt_nonneg _,?_⟩
  intro β hb r hr
  obtain ⟨hr₀,hr₂⟩ := Real.sqrt_le_iff.mp (mem_Ici.mp hr)
  obtain ⟨k,hk,hl,hu⟩ := h (r^2/2) (by linarith)
  refine ⟨k,hk,Real.sqrt_le_iff.mpr ⟨hr₀,by linarith⟩,?_⟩
  rcases hb.1.eq_or_lt with he|he
  · exact Or.inl he.symm
  right
  apply (le_div_iff₀ (Real.sqrt_pos.mpr he)).mpr
  apply (sq_le_sq₀ (mul_nonneg hr₀ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
  rw [mul_pow, Real.sq_sqrt he.le, Real.sq_sqrt (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hb.2 (sq_nonneg r)]

end SharpDistanceProfilesRationalPointsSpheres
