/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.LowLevel

/-!
# Half-modulus changes in the last three rows

The transverse basis is diagonal modulo two on the even legs. Once the
transverse scale reaches half the modulus, only its parity data matter.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Z₄" => (Fin 4 → ℤ)
local notation "Q₄" => (fun x y : Z₄ => x 3 * y 3 - (x 0 * y 0 + (x 1 * y 1 + x 2 * y 2)))

theorem last_bit {j k : ℕ} (hk : j ≤ k+1) (z t u w n r s : ℤ)
    (hu : u % 2 = 1) (hw : w % 2 = 0) (hd : (2:ℤ)^j ∣ n)
    (hb : (z : ZMod (2^j)) ≠ if k < j ∧ r%2 = 1 then 2^(j-1) else 0) :
    ¬ (2:ℤ)^j ∣ 1*z + n*t + 2^k*r*u + 2^k*s*w := by
  intro h
  have h' : (2:ℤ)^j ∣ z + 2^k*(r*u+s*w) := by
    convert dvd_sub h (dvd_mul_of_dvd_left hd t) using 1
    ring
  have h0 (x : ℤ) (hx : (2:ℤ)^j ∣ z-x) : (z : ZMod (2^j)) = x := by
    have : ((z-x:ℤ) : ZMod (2^j)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using hx)
    simpa [sub_eq_zero] using this
  apply hb
  have hv : r*u+s*w ≡ r [ZMOD 2] := by
    change (r*u+s*w)%2 = r%2
    rw [Int.add_emod,Int.mul_emod r,Int.mul_emod s,hu,hw]
    simp
  change (r*u+s*w)%2 = r%2 at hv
  have hm : (2:ℤ)^j ∣ 2^k*2 := by rw [← pow_succ]; exact pow_dvd_pow _ hk
  split_ifs with he
  · have hd' : (2:ℤ)^j ∣ 2^k*(r*u+s*w+1) := by
      exact hm.trans (mul_dvd_mul_left _ (show (2:ℤ) ∣ r*u+s*w+1 by omega))
    have hq : (2:ℤ)^j ∣ z-2^k := by
      convert dvd_sub h' hd' using 1
      ring
    have hcast := h0 _ hq
    rw [show j-1=k by omega]
    simpa using hcast
  · have hd' : (2:ℤ)^j ∣ 2^k*(r*u+s*w) := by
      by_cases hg : j ≤ k
      · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hg) _
      exact hm.trans (mul_dvd_mul_left _ (show (2:ℤ) ∣ r*u+s*w by omega))
    simpa using h0 0 (by simpa using (dvd_add_left hd').mp h')

theorem high_level {j k n : ℕ} (hj : 3 ≤ j) (hk : j ≤ k+1) (hn : 0 < n)
    (hd : (2:ℤ)^j ∣ n) (hm : (2:ℤ)^k ∣ n)
    {v : primitive 2} {t u w : Z₄}
    (hu : ∀ i, u i % 2 = ![1,0,1,1] i)
    (hw : ∀ i, w i % 2 = ![0,1,0,0] i)
    (hg : ∀ C n r s : ℤ, 0 < n → r^2+s^2 = 2*n*C →
        (∀ k : ℕ, (k:ℤ) ∣ C → (k:ℤ) ∣ n → (k:ℤ) ∣ r → (k:ℤ) ∣ s → k = 1) →
        let z := C • v.val + n • t + r • u + s • w
        z ∈ primitive 2 ∧ Q₄ v.val z = n)
    (h0 : v.val 0 % 2 = 0) (h1 : v.val 1 % 2 = 0)
    (r s : ℤ) (he : 2*(n:ℤ) = (2^k)^2*(r^2+s^2))
    (ha : (v.val 0 : ZMod (2^j)) ≠ if k < j ∧ r%2 = 1 then 2^(j-1) else 0)
    (hb : (v.val 1 : ZMod (2^j)) ≠ if k < j ∧ s%2 = 1 then 2^(j-1) else 0) :
    n ∈ spectrum (legClasses j) v := by
  refine even_level hj (show 0 < k by omega) hn hm hg h0 h1 1 r s (by rw [he]; ring)
    (fun l h _ _ _ => unit_coefficient l h) (last_bit hk _ _ _ _ _ _ _ (hu 0) (hw 0) hd ha) ?_
  convert last_bit hk _ (t 1) (w 1) (u 1) _ s r (hw 1) (hu 1) hd hb using 2
  ring

theorem orient_bits {j : ℕ} (hj : 3 ≤ j) {a b : ZMod (2^j)}
    (ht : legTest j (2*j-3) a b) :
    (a ≠ 2^(j-1) ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b ≠ 2^(j-1)) := by
  have hm : (2:ZMod (2^j))^(j-1) ≠ 0 := by
    intro h
    have hc : ((2^(j-1):ℕ) : ZMod (2^j)) = 0 := by simpa using h
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hc
    exact (not_le.mpr (pow_lt_pow_right₀ (show 1 < (2:ℕ) by decide) (by omega : j-1 < j)))
      (Nat.le_of_dvd (by positivity) hd)
  simp only [legTest,ite_eq_right (show ¬ 2*j-3 ≤ 2*j-4 by omega),ite_true] at ht
  grind

end SharpDistanceProfilesRationalPointsSpheres
