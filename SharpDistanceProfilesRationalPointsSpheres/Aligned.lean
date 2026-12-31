/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.HighLevel

/-!
# Sufficiency with the even legs first

Scale a two-square representation of the odd part, using the sum and
difference when the exponent is even. The scale selects the applicable
row, and at the first exceptional row either orientation is available.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


theorem transverse_data {e k q : ℕ} (hk : k = (e+1)/2) (ho : Odd q)
    {a b : ℤ} (he : (q:ℤ) = a^2+b^2) :
    ∃ r s : ℤ, 2*((2^e*q : ℕ):ℤ) = (2^k)^2*(r^2+s^2) ∧
      r%2 = 1 ∧ s%2 = (if e+1 = 2*k then 0 else 1) := by
  have hq : (q:ℤ)%2 = 1 := Int.odd_iff.mp (by exact_mod_cast ho)
  have hp (x : ℤ) : x^2 % 2 = x % 2 := by
    rw [sq,Int.mul_emod]
    rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h|h <;> rw [h] <;> decide
  have ha := hp a
  have hb := hp b
  push_cast
  rw [← mul_assoc,← pow_succ',← pow_mul,mul_comm k 2]
  split_ifs with h
  · rw [h,he]
    by_cases hx : a%2=1
    · exact ⟨a,b,rfl,hx,by omega⟩
    · exact ⟨b,a,by rw [add_comm (b^2)],by omega,by omega⟩
  · rw [show e=2*k by omega,pow_succ,he]
    exact ⟨a+b,a-b,by ring,by omega,by omega⟩

theorem aligned_sufficiency (j : ℕ) (hj : 3 ≤ j) (v : primitive 2)
    (h0 : v.val 0 % 2 = 0) (h1 : v.val 1 % 2 = 0)
    {e q : ℕ} (hq : 0 < q) (ho : Odd q) {a b : ℤ} (he : (q:ℤ) = a^2+b^2)
    (htest : legTest j e (v.val 0) (v.val 1)) :
    2^e*q ∈ spectrum (legClasses j) v := by
  obtain ⟨t,u,w,ht,hu,hw,hg⟩ := adapted_frame v h0 h1
  by_cases he0 : e = 0
  · rw [he0,pow_zero,one_mul]
    exact odd_level hj ht hu hw hg h0 h1 hq ho he
  let k := (e+1)/2
  have hk : k = (e+1)/2 := rfl
  have hn : 0 < 2^e*q := by positivity
  have hd (i : ℕ) (hi : i ≤ e) : (2:ℤ)^i ∣ ((2^e*q : ℕ) : ℤ) := by
    push_cast
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _
  obtain ⟨r,s,H,hr,hs⟩ := transverse_data hk ho he
  by_cases hl : k+2 ≤ j
  · apply low_level hj (show 0 < k by omega) hl hn (hd k (by omega)) hu hw hg h0 h1 r s H
    split_ifs at hs
    · left
      apply Int.odd_iff.mpr
      rw [Int.add_emod,sq,sq,Int.mul_emod r,Int.mul_emod s,hr,hs]
      decide
    · exact .inr ⟨Int.odd_iff.mpr hr,Int.odd_iff.mpr hs⟩
  have H' := high_level hj (show j ≤ k+1 by omega) hn (hd j (by omega))
    (hd k (by omega)) hu hw hg h0 h1
  by_cases hl' : k < j
  · by_cases hx : e+1 = 2*k
    · have htest' := orient_bits hj (a := v.val 0) (b := v.val 1)
        (by rwa [show 2*j-3 = e by omega])
      simp only [hx,ite_true] at hs
      rcases htest' with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact H' r s H (by simpa [hl',hr] using ha) (by simpa [hl',hs] using hb)
      · exact H' s r (by rwa [add_comm (s^2)]) (by simpa [hl',hs] using ha) (by simpa [hl',hr] using hb)
    · have hp : (v.val 0 : ZMod (2^j)) ≠ 2^(j-1) ∧ (v.val 1 : ZMod (2^j)) ≠ 2^(j-1) := by
        simpa only [legTest,ite_eq_right (show ¬e ≤ 2*j-4 by omega),ite_eq_right (show e ≠ 2*j-3 by omega),
          ite_eq_left (show e = 2*j-2 by omega)] using htest
      exact H' r s H (by simpa [hl',hr] using hp.1) (by simpa [hl',hs,hx] using hp.2)
  · have hp : (v.val 0 : ZMod (2^j)) ≠ 0 ∧ (v.val 1 : ZMod (2^j)) ≠ 0 := by
      simpa [legTest,show ¬e ≤ 2*j-4 by omega,show e ≠ 2*j-3 by omega,
        show e ≠ 2*j-2 by omega] using htest
    exact H' r s H (by simpa [hl'] using hp.1) (by simpa [hl'] using hp.2)

end SharpDistanceProfilesRationalPointsSpheres
