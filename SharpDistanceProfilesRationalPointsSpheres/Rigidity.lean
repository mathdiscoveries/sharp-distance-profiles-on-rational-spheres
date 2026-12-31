/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.PolarCompetitors

/-!
# Rigidity near a pole

Squaring and adding the transverse inequalities for both orderings
eliminates the individual legs in favor of their squared norm.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

theorem transverse_rigidity {H a b x y z : ℝ} (hH : 1 ≤ H)
    (hn : a^2 + b^2 = 2*H-1) (hs : z^2 + (x^2+y^2) = 1)
    (hc : H*(1-|z|) < 1/4)
    (h : |(H-1)*z| + (|a*x| + |b*y|) ≤ H-1)
    (h' : |(H-1)*z| + (|a*y| + |b*x|) ≤ H-1) : |z| = 1 := by
  have h0 : 0 ≤ H-1 := by linarith
  rw [abs_mul,abs_of_nonneg h0] at h h'
  have hb (r s : ℝ) (hr : (H-1)*|z| + (|r| + |s|) ≤ H-1) :
      r^2+s^2 ≤ (H*(1-|z|))^2 := by
    have hz : |z| ≤ 1 := by nlinarith [sq_abs z,sq_nonneg x,sq_nonneg y]
    have hh : |r|+|s| ≤ H*(1-|z|) := by linarith
    nlinarith [sq_abs r,sq_abs s,mul_nonneg (abs_nonneg r) (abs_nonneg s),
      pow_le_pow_left₀ (by positivity) hh 2]
  have h1 := hb _ _ h
  have h2 := hb _ _ h'
  have h3 : (2*H-1)*(1-z^2) ≤ 2*(H*(1-|z|))^2 := by
    rw [← hn,show 1-z^2 = x^2+y^2 by linarith]
    linear_combination h1 + h2
  have hz : |z| ≤ 1 := by nlinarith [sq_abs z,sq_nonneg x,sq_nonneg y]
  have hl : H*(1-|z|) ≤ (2*H-1)*(1-z^2) := by
    have : 1-|z| ≤ 1-z^2 := by nlinarith [sq_abs z,abs_nonneg z]
    exact mul_le_mul (by linarith) this (by linarith) (by linarith)
  have h4 : H*(1-|z|) = 0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left (by linarith)) |>.symm

theorem polar_rigidity {j H : ℕ} {L T : ℝ} (hh : H ∈ polarHeights j T) (hL : L ≤ H)
    (x : Sphere 2) (hx : Real.sqrt (2/(H:ℝ)) ≤ (nearest (legClasses j) L T x).toReal)
    (i : Fin 3) (hc : (H:ℝ)*(1-|x.val i|) < 1/4) : x ∈ poles := by
  have hH : (1:ℝ) ≤ H := by exact_mod_cast hh.1
  obtain ⟨v,hv,he,hd⟩ := realize_polar hh 0 (s := 1) (by decide)
  have h0 : (v.val 0 : ℝ) = (H:ℝ)-1 := by
    change v.val 3 - 1 * v.val 0 = 1 at hd
    change (v.val 3 : ℝ) = H at he
    have hd' := congrArg (Int.cast (R := ℝ)) hd
    push_cast at hd'
    linarith
  have hn : (v.val 1:ℝ)^2 + (v.val 2:ℝ)^2 = 2*(H:ℝ)-1 := by
    have hq := congrArg (Int.cast (R := ℝ)) (null_three v)
    push_cast at hq
    change (v.val 3 : ℝ) = H at he
    rw [h0,he] at hq
    nlinarith
  let p := Equiv.swap (0:Fin 3) i
  have hp : p 0 = i := Equiv.swap_apply_left _ _
  have hs : x.val i ^ 2 + (x.val (p 1)^2+x.val (p 2)^2) = 1 := by
    have h := (Equiv.sum_comp p (fun l => x.val l ^ 2)).trans (unit_sum x)
    simpa [Fin.sum_univ_succ,hp] using h
  have ha := polar_competitor (by linarith : (0:ℝ) < H) hL hh.2.1 x hx v hv he
  have hi : |x.val i| = 1 := by
    apply transverse_rigidity hH hn hs hc
    · have H1 := ha p
      simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,hp] at H1
      nth_rw 1 [← h0]
      exact H1
    · have H2 := ha ((Equiv.swap 1 2).trans p)
      simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
        Equiv.trans_apply,
        Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 3) ≠ 1) (by decide : (0:Fin 3) ≠ 2),hp] at H2
      nth_rw 1 [← h0]
      exact H2
  refine ⟨i,x.val i,abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp hi,?_⟩
  have hzero : x.val (p 1) = 0 ∧ x.val (p 2) = 0 := by
    constructor <;> nlinarith [sq_abs (x.val i),sq_nonneg (x.val (p 1)),sq_nonneg (x.val (p 2))]
  intro k
  obtain ⟨l,rfl⟩ := p.surjective k
  simp only [← hp,Equiv.apply_eq_iff_eq]
  fin_cases l
  · simp
  · exact hzero.1
  · exact hzero.2

end SharpDistanceProfilesRationalPointsSpheres
