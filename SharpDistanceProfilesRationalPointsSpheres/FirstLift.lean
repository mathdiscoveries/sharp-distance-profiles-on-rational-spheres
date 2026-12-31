/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.BitSplit
public import SharpDistanceProfilesRationalPointsSpheres.Dyadic
public import SharpDistanceProfilesRationalPointsSpheres.OddLevel

/-!
# The first simultaneous lift

The null equation modulo eight correlates the two even legs at the
first lift, before the two bits can be changed independently.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


theorem even_square_mod8 {a : ℤ} (ha : 2 ∣ a) :
    a^2 % 8 = if 4 ∣ a then 0 else 4 := by
  rw [sq,Int.mul_emod]
  rcases (show a%8 = 0 ∨ a%8 = 2 ∨ a%8 = 4 ∨ a%8 = 6 by omega) with h|h|h|h <;>
    rw [h] <;> split <;> omega

theorem first_lift (i k : Fin 3) (hik : i ≠ k) :
    legIndicator i k 2 2 0 = legIndicator i k 2 1 0 := by
  funext v
  rw [legIndicator_zero,legIndicator_zero]
  suffices h : (4 ∣ v.val i.castSucc ∧ 4 ∣ v.val k.castSucc) ↔
      (4 ∣ v.val i.castSucc ∧ 2 ∣ v.val k.castSucc) by
    norm_num [h]
  refine ⟨fun h => ⟨h.1,by have := h.2; omega⟩,?_⟩
  rintro ⟨hi,hk⟩
  refine ⟨hi,?_⟩
  obtain ⟨l,hl⟩ := third_index i k hik
  have he := v.property.2.1.trans (hl (fun t => v.val t.castSucc^2))
  change v.val 3 ^ 2 = v.val i.castSucc^2 + v.val k.castSucc^2 + v.val l.castSucc^2 at he
  have hh := odd_square_mod8 (Int.odd_iff.mp (leg_parity v).1)
  have h₁ := even_square_mod8 (show 2 ∣ v.val i.castSucc by omega)
  have h₂ := even_square_mod8 hk
  have h₄ := odd_square_mod8 (a := v.val l.castSucc)
  by_cases h : 2 ∣ v.val l.castSucc
  · have h₅ := even_square_mod8 h
    split_ifs at * <;> omega
  have h₅ := h₄ (by omega)
  split_ifs at * <;> omega

end SharpDistanceProfilesRationalPointsSpheres
