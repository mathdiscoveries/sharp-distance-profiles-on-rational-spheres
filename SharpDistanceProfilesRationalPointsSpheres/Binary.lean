/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Cone
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Tactic.FinCases

/-!
# Basic facts for the binary restriction

Reduction modulo four rules out all parity patterns except one odd
leg and odd height. A height-three direction survives every specified
level. The signed unit axes are parametrized by an index and a sign.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

theorem leg_parity (v : primitive 2) :
    Odd (v.val 3) ∧ ∃ i k : Fin 3, i ≠ k ∧
      ∀ l : Fin 3, Even (v.val l.castSucc) ↔ l = i ∨ l = k := by
  have he : v.val 3 ^ 2 = v.val 0 ^ 2 + (v.val 1 ^ 2 + v.val 2 ^ 2) := by
    simpa only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
      using! v.property.2.1
  have h0 := Int.sq_emod_four (v.val 0)
  have h1 := Int.sq_emod_four (v.val 1)
  have h2 := Int.sq_emod_four (v.val 2)
  have h3 := Int.sq_emod_four (v.val 3)
  have ho : v.val 3 % 2 = 1 := by
    by_contra hn
    have ha := v.property.2.2 2 (by
      intro i
      change (2 : ℤ) ∣ v.val i
      fin_cases i
      · change (2 : ℤ) ∣ v.val 0; omega
      · change (2 : ℤ) ∣ v.val 1; omega
      · change (2 : ℤ) ∣ v.val 2; omega
      · change (2 : ℤ) ∣ v.val 3; omega)
    omega
  have hp (l : Fin 3) : Even (v.val l.castSucc) ↔ v.val l.castSucc % 2 = 0 :=
    Int.even_iff
  refine ⟨Int.odd_iff.mpr ho,?_⟩
  have ht : v.val 0 % 2 + v.val 1 % 2 + v.val 2 % 2 = 1 := by omega
  by_cases ha : v.val 0 % 2 = 1
  · refine ⟨1,2,by decide,?_⟩
    intro l
    rw [hp]
    fin_cases l <;> norm_num <;> omega
  by_cases hb : v.val 1 % 2 = 1
  · refine ⟨0,2,by decide,?_⟩
    intro l
    rw [hp]
    fin_cases l <;> norm_num <;> omega
  refine ⟨0,1,by decide,?_⟩
  intro l
  rw [hp]
  fin_cases l <;> norm_num <;> omega

theorem binary_nonempty (j : ℕ) (hj : 3 ≤ j) :
    ∃ w : primitive 2, allowed (legClasses j) w := by
  have h : ![1,2,2,3] ∈ primitive 2 := by
    refine ⟨by decide,by decide,?_⟩
    intro n hn
    have he : (n : ℤ) ∣ 1 := hn 0
    exact Nat.eq_one_of_dvd_one (by exact_mod_cast he)
  have hm : (8 : ℕ) ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have hn (x : ℤ) (hx : 0 < x) (h' : x ≤ 2) : (x : ZMod (2^j)) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro he
    have := Int.le_of_dvd hx he
    omega
  refine ⟨⟨_,h⟩,?_⟩
  intro i
  fin_cases i
  · exact hn 1 (by decide) (by decide)
  · exact hn 2 (by decide) (by decide)
  · exact hn 2 (by decide) (by decide)

theorem pole_count : poles.ncard = 6 := by
  let s := fun b : Bool => if b then (1 : ℝ) else -1
  let f := fun p : Fin 3 × Bool => WithLp.toLp 2
    (fun k : Fin 3 => if k = p.1 then s p.2 else 0)
  have hm (p : Fin 3 × Bool) : f p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one]
    rcases p with ⟨i,b⟩
    cases b <;> simp [f,s,ite_pow]
  let g := fun p => (⟨f p,hm p⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have he : poles = range g := by
    ext x
    constructor
    · rintro ⟨i,t,ht,hx⟩
      rcases ht with rfl|rfl
      · refine ⟨(i,true),Subtype.ext ?_⟩
        ext k
        exact (hx k).symm
      · refine ⟨(i,false),Subtype.ext ?_⟩
        ext k
        exact (hx k).symm
    · rintro ⟨⟨i,b⟩,rfl⟩
      exact ⟨i,s b,by cases b <;> simp [s],fun _ => rfl⟩
  have hi : Function.Injective g := by
    rintro ⟨i,b⟩ ⟨k,c⟩ h
    have he' := congrArg (fun x => x.val i) h
    by_cases h' : i = k
    · subst k
      cases b <;> cases c <;> first | rfl | norm_num [g,f,s] at he'
    cases b <;> norm_num [g,f,s,h'] at he'
  rw [he,ncard_range_of_injective hi,Nat.card_eq_fintype_card]
  decide

end SharpDistanceProfilesRationalPointsSpheres
