/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Adapted

/-!
# Reading the first two legs of a vector in the adapted basis

For an odd pairing, a sign choice puts the first leg in the class two
modulo four. The null equation then protects the third leg as well.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Z₄" => (Fin 4 → ℤ)
local notation "Q₄" => (fun x y : Z₄ => x 3 * y 3 - (x 0 * y 0 + (x 1 * y 1 + x 2 * y 2)))

theorem odd_square_mod8 {a : ℤ} (ha : a % 2 = 1) : a^2 % 8 = 1 := by
  rw [sq,Int.mul_emod]
  have : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  rcases this with h|h|h|h <;> rw [h] <;> decide

theorem first_legs {j : ℕ} (hj : 3 ≤ j) (v : primitive 2)
    (h : (v.val 0 % 4 = 2 ∧ v.val 1 % 2 = 1) ∨
      (v.val 0 % 2 = 0 ∧ v.val 1 % 2 = 0 ∧
      ¬ (2:ℤ)^j ∣ v.val 0 ∧ ¬ (2:ℤ)^j ∣ v.val 1)) :
    allowed (legClasses j) v := by
  have h2 : (2:ℤ) ∣ 2^j := dvd_pow_self _ (by omega)
  have h4 : (4:ℤ) ∣ 2^j := pow_dvd_pow 2 (show 2 ≤ j by omega)
  apply legs_allowed.mpr
  intro i hi
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb,hc,hd⟩
  · have hi' := h4.trans hi
    fin_cases i
    · change (4:ℤ) ∣ v.val 0 at hi'
      omega
    · change (4:ℤ) ∣ v.val 1 at hi'
      omega
    change (4:ℤ) ∣ v.val 2 at hi'
    have he := null_three v
    have h3 := odd_square_mod8 (Int.odd_iff.mp (leg_parity v).1)
    have h1 := odd_square_mod8 hb
    have h0 : v.val 0 ^ 2 % 8 = 4 := by
      rw [sq,Int.mul_emod]
      rcases (show v.val 0 % 8 = 2 ∨ v.val 0 % 8 = 6 by omega) with hh|hh <;> rw [hh] <;> decide
    obtain ⟨z,hz⟩ := hi'
    rw [hz] at he
    ring_nf at he
    omega
  · fin_cases i
    · exact hc hi
    · exact hd hi
    have he := null_three v
    have h3 := odd_square_mod8 (Int.odd_iff.mp (leg_parity v).1)
    have hz : (2:ℤ) ∣ v.val 2 := h2.trans hi
    have hs (a : ℤ) (h : a % 2 = 0) : (2:ℤ) ∣ a^2 := dvd_pow (Int.dvd_of_emod_eq_zero h) (by decide)
    have hh0 := hs _ ha
    have hh1 := hs _ hb
    have hh2 := hs (v.val 2) (by omega)
    omega

theorem unit_coefficient (k : ℕ) (h : (k:ℤ) ∣ 1) : k = 1 := by
  exact Nat.eq_one_of_dvd_one (by exact_mod_cast h)

/-- The transverse norm equation at an odd level uses the sum and difference
of the two square roots in the given representation. -/
theorem odd_level {j : ℕ} (hj : 3 ≤ j) {v : primitive 2} {t u w : Z₄}
    (ht : ∀ i, t i % 2 = ![1,0,0,1] i)
    (hu : ∀ i, u i % 2 = ![1,0,1,1] i)
    (hw : ∀ i, w i % 2 = ![0,1,0,0] i)
    (hg : ∀ C n r s : ℤ, 0 < n → r^2+s^2 = 2*n*C →
        (∀ k : ℕ, (k:ℤ) ∣ C → (k:ℤ) ∣ n → (k:ℤ) ∣ r → (k:ℤ) ∣ s → k = 1) →
        let z := C • v.val + n • t + r • u + s • w
        z ∈ primitive 2 ∧ Q₄ v.val z = n)
    (h0 : v.val 0 % 2 = 0) (h1 : v.val 1 % 2 = 0)
    {n : ℕ} (hn : 0 < n) (ho : Odd n) {a b : ℤ} (he : (n:ℤ) = a^2+b^2) :
    n ∈ spectrum (legClasses j) v := by
  have hN : (n:ℤ) % 2 = 1 := Int.odd_iff.mp (by exact_mod_cast ho)
  have hp (x : ℤ) : x^2 % 2 = x % 2 := by
    rw [sq,Int.mul_emod]
    rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h|h <;> rw [h] <;> decide
  have ha := hp a
  have hb := hp b
  have ht0 : t 0 % 2 = 1 := ht 0
  have ht1 : t 1 % 2 = 0 := ht 1
  have hu0 : u 0 % 2 = 1 := hu 0
  have hu1 : u 1 % 2 = 0 := hu 1
  have hw0 : w 0 % 2 = 0 := hw 0
  have hw1 : w 1 % 2 = 1 := hw 1
  have hm (x y : ℤ) : x*y % 2 = (x%2)*(y%2) := by
    rw [Int.mul_emod]
    rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h|h <;>
      rcases (show y % 2 = 0 ∨ y % 2 = 1 by omega) with g|g <;> rw [h,g] <;> decide
  have hs : (a-b)%2 = 1 := by omega
  have hr : (a+b)%2 = 1 := by omega
  have hp0 := hm n (t 0)
  have hp1 := hm (a-b) (w 0)
  have hp2 := hm (a+b) (u 0)
  rw [hN,ht0] at hp0
  rw [hs,hw0] at hp1
  rw [hr,hu0] at hp2
  obtain ⟨r,hr',hz⟩ : ∃ r : ℤ, r^2 = (a+b)^2 ∧
      (v.val 0 + n*t 0 + r*u 0 + (a-b)*w 0)%4 = 2 := by
    by_cases hx : (v.val 0 + n*t 0 + (a+b)*u 0 + (a-b)*w 0)%4 = 2
    · exact ⟨_,rfl,hx⟩
    · exact ⟨-(a+b),neg_sq _,by rw [neg_mul]; omega⟩
  have H := hg 1 n r (a-b) (by exact_mod_cast hn)
    (by rw [hr',he]; ring) (fun k h _ _ _ => unit_coefficient k h)
  let z : primitive 2 := ⟨_,H.1⟩
  refine ⟨hn,z,first_legs hj z (.inl ⟨?_,?_⟩), (pair_three v z).trans H.2⟩
  · simpa [z] using hz
  · have ht' := hm n (t 1)
    have hu' := hm r (u 1)
    have hw' := hm (a-b) (w 1)
    rw [ht1,mul_zero] at ht'
    rw [hu1,mul_zero] at hu'
    rw [hs,hw1] at hw'
    simp only [z,one_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    omega

end SharpDistanceProfilesRationalPointsSpheres
