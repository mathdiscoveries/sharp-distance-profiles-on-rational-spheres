/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Binary

/-!
# Tests on the two even legs

At level one both second bits can change. For higher levels the axial
change is divisible by the next power of two on even transverse inputs.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


/-- Indicator of simultaneous divisibility by powers of two after a shear
of parameter twice m with axis k and transverse leg i. -/
def legIndicator (i k : Fin 3) (l r : ℕ) (m : ℤ) (v : primitive 2) : ℝ :=
  let x := v.val i.castSucc
  let y := v.val k.castSucc
  let z := v.val 3 - y
  if (2:ℤ)^l ∣ x + 2*m*z ∧ (2:ℤ)^r ∣ y + (2*m*x + 2*m^2*z) then 1 else 0

theorem legIndicator_zero (i k : Fin 3) (l r : ℕ) (v : primitive 2) :
    legIndicator i k l r 0 v =
      if (2:ℤ)^l ∣ v.val i.castSucc ∧ (2:ℤ)^r ∣ v.val k.castSucc then 1 else 0 := by
  simp [legIndicator]

theorem bit_flip (x z : ℤ) (l : ℕ) (hz : Odd z) :
    ((2:ℤ)^(l+1) ∣ x + 2^l*z) ↔ (2:ℤ)^l ∣ x ∧ ¬ (2:ℤ)^(l+1) ∣ x := by
  have h := dvd_mul_right ((2:ℤ)^l) z
  rw [pow_succ]
  by_cases hx : (2:ℤ)^l ∣ x
  · obtain ⟨u,rfl⟩ := hx
    rw [← mul_add,mul_dvd_mul_iff_left (by positivity : (2:ℤ)^l ≠ 0),
      mul_dvd_mul_iff_left (by positivity : (2:ℤ)^l ≠ 0)]
    obtain ⟨b,hb⟩ := hz
    simp only [dvd_mul_right,true_and]
    omega
  · exact iff_of_false (fun he => hx ((dvd_add_left h).mp
      ((dvd_mul_right _ _).trans he))) (fun he => hx he.1)

theorem axial_bits {l r : ℕ} (hl : 1 ≤ l) (hr : r ≤ l+1) (hb : l = 1 → r = 1)
    {x : ℤ} (hx : 2 ∣ x) (z : ℤ) :
    (2:ℤ)^r ∣ 2*2^(l-1)*x + 2*(2^(l-1))^2*z := by
  obtain ⟨x,rfl⟩ := hx
  have h₁ : r ≤ l-1+2 := by omega
  have h₂ : r ≤ (l-1)*2+1 := by omega
  convert dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow (2:ℤ) h₁) x)
    (dvd_mul_of_dvd_left (pow_dvd_pow (2:ℤ) h₂) z) using 1
  rw [pow_add,pow_add,pow_mul]
  ring

theorem split_bits {l r : ℕ} (hl : 1 ≤ l) (hr : 1 ≤ r)
    (hr' : r ≤ l+1) (hb : l = 1 → r = 1) (x y z : ℤ) (hh : Odd (z+y)) :
    (if (2:ℤ)^(l+1) ∣ x ∧ (2:ℤ)^r ∣ y then (1:ℝ) else 0) +
    (if (2:ℤ)^(l+1) ∣ x + 2*2^(l-1)*z ∧ (2:ℤ)^r ∣ y + (2*2^(l-1)*x + 2*(2^(l-1))^2*z)
      then 1 else 0) = if (2:ℤ)^l ∣ x ∧ (2:ℤ)^r ∣ y then 1 else 0 := by
  have he : (2:ℤ)*2^(l-1) = 2^l := by
    rw [mul_comm,← pow_succ,Nat.sub_add_cancel hl]
  have ht : (2:ℤ) ∣ 2^(l+1) := dvd_pow_self _ (by omega)
  have hu : (2:ℤ) ∣ 2^l := dvd_pow_self _ (by omega)
  rw [he]
  by_cases hx : (2:ℤ) ∣ x
  · have ha := axial_bits hl hr' hb hx z
    rw [he] at ha
    simp only [dvd_add_left ha]
    by_cases hy : (2:ℤ)^r ∣ y
    · have hz : Odd z := by
        have hy' := (dvd_pow_self (2:ℤ) (show r ≠ 0 by omega)).trans hy
        rw [Int.odd_iff] at hh ⊢
        omega
      simp only [bit_flip x z l hz]
      by_cases h : (2:ℤ)^(l+1) ∣ x
      · simp [hy,h,(pow_dvd_pow (2:ℤ) l.le_succ).trans h]
      · simp [hy,h]
    simp [hy]
  have hn : ¬ (2:ℤ)^(l+1) ∣ x + 2^l*z :=
    fun h => hx ((dvd_add_left (dvd_mul_of_dvd_left hu z)).mp (ht.trans h))
  have hn' : ¬ (2:ℤ)^(l+1) ∣ x := fun h => hx (ht.trans h)
  have hn'' : ¬ (2:ℤ)^l ∣ x := fun h => hx (hu.trans h)
  simp [hn,hn',hn'']

theorem split_leg (i k : Fin 3) {l r : ℕ} (hl : 1 ≤ l) (hr : 1 ≤ r)
    (hr' : r ≤ l+1) (hb : l = 1 → r = 1) :
    legIndicator i k (l+1) r 0 + legIndicator i k (l+1) r (2^(l-1)) =
      legIndicator i k l r 0 := by
  funext v
  rw [Pi.add_apply,legIndicator_zero,legIndicator_zero]
  exact split_bits hl hr hr' hb _ _ (v.val 3 - v.val k.castSucc)
    (by simpa using (leg_parity v).1)

end SharpDistanceProfilesRationalPointsSpheres
