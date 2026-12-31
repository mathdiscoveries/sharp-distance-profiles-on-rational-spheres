/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.ShellCard
public import SharpDistanceProfilesRationalPointsSpheres.Catalan
public import Mathlib.NumberTheory.ZetaValues

/-!
# A convolution for the inverse squared norms

The odd terms of the character series are Catalan's series.
Absolute convergence permits grouping its product with the
reciprocal squares by the product of the indices.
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

theorem catalan_character : HasSum (fun m : ℕ => (χ₄ m : ℝ) / (m:ℝ)^2)
    (∑' l, catalanTerm l) := by
  have h : Function.Injective (fun l : ℕ => 2*l+1) := by intro a b e; dsimp at e; omega
  rw [← h.hasSum_iff]
  · have E : (fun l : ℕ => (χ₄ (↑(2*l+1:ℕ)) : ℝ) / ((2*l+1:ℕ):ℝ)^2) = catalanTerm := by
      funext l
      rw [χ₄_eq_neg_one_pow (by omega),show (2*l+1)/2 = l by omega]
      simp [catalanTerm]
    rw [Function.comp_def,E]
    exact catalan_summable.hasSum
  intro m hm
  have e : m%2 = 0 := by
    by_contra he
    exact hm ⟨m/2, by dsimp; omega⟩
  rw [χ₄_nat_eq_if_mod_four,ite_eq_left e]; simp

theorem shell_convolution (n : ℕ) :
    (∑' b : (fun p : ℕ × ℕ => p.1 * p.2) ⁻¹' {n},
      ((χ₄ b.val.1 : ℝ) / (b.val.1 : ℝ)^2) * (1 / (b.val.2 : ℝ)^2)) =
    (∑ m ∈ n.divisors, (χ₄ m : ℝ)) / (n:ℝ)^2 := by
  by_cases hn : n = 0
  · subst n
    rw [show (∑ m ∈ Nat.divisors 0, (χ₄ m : ℝ)) / (↑(0:ℕ) : ℝ)^2 = 0 by simp]
    refine (tsum_congr (g := fun _ => (0:ℝ)) fun b => ?_).trans tsum_zero
    rcases Nat.mul_eq_zero.mp (show b.val.1 * b.val.2 = 0 from b.property) with e|e <;> simp [e]
  rw [show (fun p : ℕ × ℕ => p.1 * p.2) ⁻¹' {n} = n.divisorsAntidiagonal by ext; simp [hn],
    Finset.tsum_subtype' n.divisorsAntidiagonal
      (fun p => ((χ₄ p.1 : ℝ) / (p.1:ℝ)^2) * (1 / (p.2:ℝ)^2)),
    Nat.sum_divisorsAntidiagonal (fun x y => ((χ₄ x : ℝ) / (x:ℝ)^2) * (1 / (y:ℝ)^2)),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [div_mul_div_comm,mul_one,← mul_pow,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.mem_divisors.mp hm).1]

theorem shell_series :
    HasSum (fun n : ℕ => (normShell n).card * ((n:ℝ)^2)⁻¹)
      (4 * ((∑' l, catalanTerm l) * (Real.pi^2 / 6))) := by
  have hs := summable_mul_of_summable_norm catalan_character.summable.norm
    hasSum_zeta_two.summable.norm
  have H := ((catalan_character.mul hasSum_zeta_two hs).tsum_fiberwise
    (fun p : ℕ × ℕ => p.1 * p.2)).mul_left 4
  refine H.congr_fun fun n => ?_
  rw [shell_convolution]
  by_cases hn : n = 0
  · simp [hn]
  rw [shell_card n (Nat.pos_of_ne_zero hn),div_eq_mul_inv,mul_assoc]

end SharpDistanceProfilesRationalPointsSpheres
