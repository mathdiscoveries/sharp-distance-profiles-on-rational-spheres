/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Aligned
public import SharpDistanceProfilesRationalPointsSpheres.BinaryRatios

/-!
# The pairing table in arbitrary coordinate order

Permute the two specified even legs into the first two slots to apply the
construction and transport the resulting vector back to the original order.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


theorem reorder_legs (v : primitive 2) (p : Equiv.Perm (Fin 3)) :
    ∃ w : primitive 2, w.val (Fin.last 3) = v.val (Fin.last 3) ∧
      ∀ i : Fin 3, w.val i.castSucc = v.val (p i).castSucc := by
  let z := Fin.snoc (α := fun _ => ℤ) (fun i : Fin 3 => v.val (p i).castSucc) (v.val (Fin.last 3))
  have ht : z (Fin.last 3) = v.val (Fin.last 3) := by simp only [z,Fin.snoc_last]
  have hs (i : Fin 3) : z i.castSucc = v.val (p i).castSucc := by simp only [z,Fin.snoc_castSucc]
  refine ⟨⟨z,?_⟩,ht,hs⟩
  refine ⟨ht.symm ▸ v.property.1,?_,?_⟩
  · simp only [ht,hs]
    exact v.property.2.1.trans (Equiv.sum_comp p (fun i => v.val i.castSucc^2)).symm
  · intro n hn
    apply v.property.2.2 n
    intro l
    refine Fin.lastCases ?_ (fun i => ?_) l
    · exact ht ▸ hn (Fin.last 3)
    · simpa only [hs,Equiv.apply_symm_apply] using hn (p.symm i).castSucc

theorem reorder_spectrum (j : ℕ) (v : primitive 2) (i k : Fin 3) (hik : i ≠ k) :
    ∃ v' : primitive 2, v'.val 0 = v.val i.castSucc ∧ v'.val 1 = v.val k.castSucc ∧
      spectrum (legClasses j) v' ⊆ spectrum (legClasses j) v := by
  let a := Equiv.swap (0 : Fin 3) i
  have ha : a 0 = i := Equiv.swap_apply_left _ _
  have hn : (0:Fin 3) ≠ a.symm k := fun h => hik (by rw [← ha,h,Equiv.apply_symm_apply])
  let p := (Equiv.swap (1:Fin 3) (a.symm k)).trans a
  have hp : p 0 = i := by
    simp only [p,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 3) ≠ 1) hn,ha]
  have hq : p 1 = k := by simp [p]
  obtain ⟨v',ht,hs⟩ := reorder_legs v p
  refine ⟨v',by rw [← hp]; exact hs 0,by rw [← hq]; exact hs 1,?_⟩
  rintro n ⟨h,w,hw,he⟩
  obtain ⟨w',ht',hs'⟩ := reorder_legs w p.symm
  refine ⟨h,w',legs_allowed.mpr (fun l => by rw [hs']; exact legs_allowed.mp hw _),?_⟩
  rw [ht']
  rw [ht] at he
  rw [← Equiv.sum_comp p (fun l => v.val l.castSucc * w'.val l.castSucc)]
  simpa only [hs,hs',Equiv.symm_apply_apply] using he

theorem pairing_criterion (j : ℕ) (hj : 3 ≤ j) (v : primitive 2) (i k : Fin 3)
    (hik : i ≠ k) (hi : Even (v.val i.castSucc)) (hk : Even (v.val k.castSucc))
    {e q : ℕ} (hq : 0 < q) (ho : Odd q) :
    2^e*q ∈ spectrum (legClasses j) v ↔
      (∃ a b : ℤ, (q:ℤ) = a^2+b^2) ∧ legTest j e (v.val i.castSucc) (v.val k.castSucc) := by
  refine ⟨pairing_necessity j hj v i k hik hi hk hq ho,?_⟩
  rintro ⟨⟨a,b,he⟩,ht⟩
  obtain ⟨v',h0,h1,H⟩ := reorder_spectrum j v i k hik
  apply H
  exact aligned_sufficiency j hj v' (by rw [h0]; exact Int.even_iff.mp hi)
    (by rw [h1]; exact Int.even_iff.mp hk) hq ho he (by rwa [h0,h1])

theorem first_rows (j : ℕ) (hj : 3 ≤ j) (v : primitive 2) (e q : ℕ) (he : e ≤ 2)
    (hq : 0 < q) (ho : Odd q) (hs : ∃ a b : ℤ, (q:ℤ) = a^2+b^2) :
    2^e*q ∈ spectrum (legClasses j) v := by
  obtain ⟨i,k,hik,h⟩ := (leg_parity v).2
  apply (pairing_criterion j hj v i k hik ((h i).mpr (.inl rfl)) ((h k).mpr (.inr rfl)) hq ho).mpr
  exact ⟨hs,by simp only [legTest,ite_eq_left (show e ≤ 2*j-4 by omega)]⟩

theorem half_threshold (j : ℕ) (hj : 3 ≤ j) : IsLeast (ratios (legClasses j)) (1/2) :=
  binary_threshold j hj (first_rows j hj)

end SharpDistanceProfilesRationalPointsSpheres
