/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.BitSplit
public import SharpDistanceProfilesRationalPointsSpheres.PolarCoordinates

/-!
# Partition by the even legs

The three pairs of spatial positions partition the primitive cone by
parity. Within each piece only its two even positions can be excluded.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


theorem pair_partition :
    legIndicator 0 1 1 1 0 + legIndicator 0 2 1 1 0 + legIndicator 1 2 1 1 0 =
      (1 : primitive 2 → ℝ) := by
  funext v
  obtain ⟨i,k,hi,h⟩ := (leg_parity v).2
  simp only [Pi.add_apply,legIndicator_zero,pow_one,← even_iff_two_dvd,h,Pi.one_apply]
  fin_cases i <;> fin_cases k <;> first | exact (hi rfl).elim | norm_num

theorem allowed_even_legs {j : ℕ} (hj : 1 ≤ j) (v : primitive 2) (i k : Fin 3)
    (hik : i ≠ k) (hi : 2 ∣ v.val i.castSucc) (hk : 2 ∣ v.val k.castSucc) :
    allowed (legClasses j) v ↔ ¬ (2:ℤ)^j ∣ v.val i.castSucc ∧ ¬ (2:ℤ)^j ∣ v.val k.castSucc := by
  rw [legs_allowed]
  refine ⟨fun h => ⟨h i,h k⟩,?_⟩
  rintro ⟨hx,hy⟩ l hl
  have he := (dvd_pow_self (2:ℤ) (show j ≠ 0 by omega)).trans hl
  obtain ⟨a,b,_,h⟩ := (leg_parity v).2
  simp only [even_iff_two_dvd] at h
  have ha := (h i).mp hi
  have hb := (h k).mp hk
  have hc := (h l).mp he
  have : l = i ∨ l = k := by grind
  rcases this with rfl|rfl
  · exact hx hl
  · exact hy hl

theorem pair_subtraction {j : ℕ} (hj : 1 ≤ j) (i k : Fin 3) (hik : i ≠ k) :
    (fun v => if allowed (legClasses j) v then (1:ℝ) else 0) * legIndicator i k 1 1 0 =
      legIndicator i k 1 1 0 - legIndicator i k j 1 0 - legIndicator k i j 1 0 +
        legIndicator i k j j 0 := by
  funext v
  simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,legIndicator_zero,pow_one]
  have hd := dvd_pow_self (2:ℤ) (show j ≠ 0 by omega)
  by_cases hx : 2 ∣ v.val i.castSucc
  · by_cases hy : 2 ∣ v.val k.castSucc
    · simp only [allowed_even_legs hj v i k hik hx hy,hx,hy,and_true,ite_true,mul_one]
      split_ifs <;> first | ring1 | tauto
    · have hny : ¬ (2:ℤ)^j ∣ v.val k.castSucc := fun h => hy (hd.trans h)
      simp [hy,hny]
  have hnx : ¬ (2:ℤ)^j ∣ v.val i.castSucc := fun h => hx (hd.trans h)
  simp [hx,hnx]

end SharpDistanceProfilesRationalPointsSpheres
