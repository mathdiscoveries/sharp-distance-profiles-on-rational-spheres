/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.OddLevel
public import SharpDistanceProfilesRationalPointsSpheres.Avoid

/-!
# Even pairings below the exceptional rows

Adjust the transverse coordinates independently. For an odd transverse
norm we translate by twice the norm and correct the leading coefficient.
For two odd coordinates sign changes suffice.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Z₄" => (Fin 4 → ℤ)
local notation "Q₄" => (fun x y : Z₄ => x 3 * y 3 - (x 0 * y 0 + (x 1 * y 1 + x 2 * y 2)))

theorem even_level {j k n : ℕ} (hj : 3 ≤ j) (hk : 0 < k) (hn : 0 < n)
    (hd : (2:ℤ)^k ∣ n) {v : primitive 2} {t u w : Z₄}
    (hg : ∀ C n r s : ℤ, 0 < n → r^2+s^2 = 2*n*C →
        (∀ k : ℕ, (k:ℤ) ∣ C → (k:ℤ) ∣ n → (k:ℤ) ∣ r → (k:ℤ) ∣ s → k = 1) →
        let z := C • v.val + n • t + r • u + s • w
        z ∈ primitive 2 ∧ Q₄ v.val z = n)
    (h0 : v.val 0 % 2 = 0) (h1 : v.val 1 % 2 = 0)
    (C r s : ℤ) (he : ((2:ℤ)^k*r)^2+(2^k*s)^2 = 2*n*C)
    (hc : ∀ l : ℕ, (l:ℤ) ∣ C → (l:ℤ) ∣ n →
      (l:ℤ) ∣ 2^k*r → (l:ℤ) ∣ 2^k*s → l = 1)
    (ha : ¬ (2:ℤ)^j ∣ C*v.val 0 + n*t 0 + 2^k*r*u 0 + 2^k*s*w 0)
    (hb : ¬ (2:ℤ)^j ∣ C*v.val 1 + n*t 1 + 2^k*r*u 1 + 2^k*s*w 1) :
    n ∈ spectrum (legClasses j) v := by
  have H := hg C n _ _ (by exact_mod_cast hn) he hc
  let z : primitive 2 := ⟨_,H.1⟩
  have hh : (2:ℤ) ∣ 2^k := dvd_pow_self _ hk.ne'
  have hz (i : Fin 4) (hi : v.val i % 2 = 0) : z.val i % 2 = 0 := by
    apply Int.emod_eq_zero_of_dvd
    exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hi) C)
      (dvd_mul_of_dvd_left (hh.trans hd) (t i)))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hh r) (u i)))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hh s) (w i))
  exact ⟨hn,z,first_legs hj z (.inr ⟨hz 0 h0,hz 1 h1,ha,hb⟩),(pair_three v z).trans H.2⟩

theorem shifted_primitive {k n : ℕ} {f : ℤ} (h : 2*(n:ℤ) = (2^k)^2*f)
    (r s a b : ℤ) (l : ℕ)
    (hc : (l:ℤ) ∣ 1 + 4*(r*a+s*b+f*(a^2+b^2))) (hn : (l:ℤ) ∣ n)
    (hr : (l:ℤ) ∣ 2^k*(r+2*a*f)) (hs : (l:ℤ) ∣ 2^k*(s+2*b*f)) :
    l = 1 := by
  have ho := (Int.isCoprime_two_left.mpr (show Odd (1 + 4*(r*a+s*b+f*(a^2+b^2))) from
    Int.odd_iff.mpr (by omega))).of_isCoprime_of_dvd_right hc
  have hm : IsCoprime (l:ℤ) (2^k) := ho.symm.pow_right
  have hf : (l:ℤ) ∣ f := hm.pow_right.dvd_of_dvd_mul_left (h ▸ dvd_mul_of_dvd_right hn 2)
  have hR := (dvd_add_left (dvd_mul_of_dvd_right hf (2*a))).mp (hm.dvd_of_dvd_mul_left hr)
  have hS := (dvd_add_left (dvd_mul_of_dvd_right hf (2*b))).mp (hm.dvd_of_dvd_mul_left hs)
  apply unit_coefficient
  exact (dvd_add_left (dvd_mul_of_dvd_right (dvd_add
    (dvd_add (dvd_mul_of_dvd_left hR a) (dvd_mul_of_dvd_left hS b))
    (dvd_mul_of_dvd_left hf (a^2+b^2))) 4)).mp hc

theorem low_level {j k n : ℕ} (hj : 3 ≤ j) (hk : 0 < k) (hl : k+2 ≤ j) (hn : 0 < n)
    (hd : (2:ℤ)^k ∣ n) {v : primitive 2} {t u w : Z₄}
    (hu : ∀ i, u i % 2 = ![1,0,1,1] i)
    (hw : ∀ i, w i % 2 = ![0,1,0,0] i)
    (hg : ∀ C n r s : ℤ, 0 < n → r^2+s^2 = 2*n*C →
        (∀ k : ℕ, (k:ℤ) ∣ C → (k:ℤ) ∣ n → (k:ℤ) ∣ r → (k:ℤ) ∣ s → k = 1) →
        let z := C • v.val + n • t + r • u + s • w
        z ∈ primitive 2 ∧ Q₄ v.val z = n)
    (h0 : v.val 0 % 2 = 0) (h1 : v.val 1 % 2 = 0)
    (r s : ℤ) (he : 2*(n:ℤ) = (2^k)^2*(r^2+s^2))
    (hp : Odd (r^2+s^2) ∨ (Odd r ∧ Odd s)) :
    n ∈ spectrum (legClasses j) v := by
  have h4 : 4*(2:ℤ)^k ∣ 2^j := by
    rw [mul_comm,show (4:ℤ) = 2^2 by decide,← pow_add]
    exact pow_dvd_pow _ hl
  obtain ⟨a,ha,hA⟩ := avoid_leg (v.val 0) (t 0) (u 0) (w 0) n r s (hu 0) (hw 0) hd
  obtain ⟨b,hb,hB⟩ := avoid_leg (v.val 1) (t 1) (w 1) (u 1) n s r (hw 1) (hu 1) hd
  have H (x y C : ℤ) (hx : Odd x) (hy : Odd y) (hc : C%4 = 1)
      (h : (2^k*(r+2*a*x))^2+(2^k*(s+2*b*y))^2 = 2*n*C)
      (hgcd : ∀ l : ℕ, (l:ℤ) ∣ C → (l:ℤ) ∣ n →
        (l:ℤ) ∣ 2^k*(r+2*a*x) → (l:ℤ) ∣ 2^k*(s+2*b*y) → l = 1) :
      n ∈ spectrum (legClasses j) v := by
    refine even_level hj hk hn hd hg h0 h1 C _ _ h hgcd ?_ ?_
    · intro hh
      apply hA C x (b*y) hc hx
      convert h4.trans hh using 1
      ring
    · intro hh
      apply hB C y (a*x) hc hy
      convert h4.trans hh using 1
      ring
  rcases hp with ho|⟨hr,hs⟩
  · refine H _ _ (1 + 4*(r*a+s*b+(r^2+s^2)*(a^2+b^2))) ho ho (by omega) ?_
      (shifted_primitive he r s a b)
    rw [he]
    ring
  · refine H (-r) (-s) 1 hr.neg hs.neg (by decide) ?_ (fun l hl _ _ _ => unit_coefficient l hl)
    rw [he]
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> ring

end SharpDistanceProfilesRationalPointsSpheres
