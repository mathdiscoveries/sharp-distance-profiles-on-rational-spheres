/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.FourForm

/-!
# Coordinates at the third axis

The coefficient of the opposite null vector gives the pairing.
The four coefficients can all be recovered integrally.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Z₄" => (Fin 4 → ℤ)
local notation "Q₄" => (fun x y : Z₄ => x 3 * y 3 - (x 0 * y 0 + (x 1 * y 1 + x 2 * y 2)))

theorem small_axis (v : primitive 2) (h0 : v.val 0 % 2 = 0) (h1 : v.val 1 % 2 = 0)
    (h : v.val 3 ≥ |v.val 0| + |v.val 1| + |v.val 2|) :
    ∃ a : ℤ, a^2 = 1 ∧ v.val = ![0,0,a,1] := by
  have h3 : 0 < v.val 3 := v.property.1
  have h2 := null_three v
  have ho := Int.odd_iff.mp (leg_parity v).1
  have he : v.val 2 % 2 = 1 := by
    have hp (x : ℤ) : x^2%2 = x%2 := by
      rw [sq,Int.mul_emod]
      rcases Int.emod_two_eq_zero_or_one x with hx|hx <;> rw [hx] <;> decide
    have := hp (v.val 0)
    have := hp (v.val 1)
    have := hp (v.val 2)
    have := hp (v.val 3)
    omega
  have hx : |v.val 2| > 0 := abs_pos.mpr (by omega)
  have hy := sq_le_sq₀ (by positivity) h3.le |>.mpr h
  have hz : |v.val 0| + |v.val 1| = 0 := by
    have ha := abs_nonneg (v.val 0)
    have hb := abs_nonneg (v.val 1)
    nlinarith [sq_abs (v.val 0),sq_abs (v.val 1),sq_abs (v.val 2),
      mul_nonneg ha hb,mul_nonneg ha hx.le,mul_nonneg hb hx.le,
      show 1 ≤ |v.val 2| by omega, mul_nonneg (add_nonneg ha hb) (show 0 ≤ |v.val 2|-1 by omega)]
  have ha : v.val 0 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (v.val 0), abs_nonneg (v.val 1)])
  have hb : v.val 1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (v.val 0), abs_nonneg (v.val 1)])
  rw [ha,hb] at h2
  have hc : v.val 2 = v.val 3 ∨ v.val 2 = -v.val 3 := sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith)
  have ht : v.val 3 = 1 := by
    have hn := v.property.2.2 (v.val 3).toNat (by
      rw [Int.toNat_of_nonneg h3.le]
      intro i
      fin_cases i
      · exact ha.symm ▸ dvd_zero _
      · exact hb.symm ▸ dvd_zero _
      · change v.val 3 ∣ v.val 2
        rcases hc with h|h <;> simp [h]
      · exact dvd_refl _)
    omega
  refine ⟨v.val 2,by nlinarith,?_⟩
  funext i
  fin_cases i
  · exact ha
  · exact hb
  · rfl
  · exact ht

theorem axis_frame (v : primitive 2) {a : ℤ} (ha : a^2 = 1) (hv : v.val = ![0,0,a,1]) :
    ∃ t u w : Z₄,
      (∀ i, t i % 2 = ![1,0,0,1] i) ∧
      (∀ i, u i % 2 = ![1,0,1,1] i) ∧
      (∀ i, w i % 2 = ![0,1,0,0] i) ∧
      ∀ C n r s : ℤ, 0 < n → r^2+s^2 = 2*n*C →
        (∀ k : ℕ, (k:ℤ) ∣ C → (k:ℤ) ∣ n → (k:ℤ) ∣ r → (k:ℤ) ∣ s → k = 1) →
        let z := C • v.val + n • t + r • u + s • w
        z ∈ primitive 2 ∧ Q₄ v.val z = n := by
  have ho : a%2 = 1 := by have := sq_eq_one_iff.mp ha; omega
  refine ⟨![1,0,0,1],![1,0,a,1],![0,1,0,0],by decide,?_,by decide,?_⟩
  · intro i
    fin_cases i <;> first | rfl | exact ho
  intro C n r s hn he hg
  dsimp only
  rw [hv]
  let z : Z₄ := ![n+r,s,a*(C+r),C+n+r]
  have hz : C • (![0,0,a,1] : Z₄) + n • ![1,0,0,1] + r • ![1,0,a,1] + s • ![0,1,0,0] = z := by
    ext i
    fin_cases i <;> simp [z]; ring
  rw [hz]
  have hp : 0 < C+n+r := by
    have h : 0 < n*(C+n+r) := by nlinarith [sq_nonneg (r+n)]
    exact pos_of_mul_pos_right h hn.le
  refine ⟨⟨hp,?_,?_⟩,?_⟩
  · simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    change (C+n+r)^2 = (n+r)^2 + (s^2 + (a*(C+r))^2)
    rw [mul_pow,ha]
    nlinarith
  · intro k h
    have ht : (k:ℤ) ∣ C+n+r := h 3
    have hr : (k:ℤ) ∣ n+r := h 0
    have hc : (k:ℤ) ∣ C := by simpa [add_assoc] using dvd_sub ht hr
    have hx : (k:ℤ) ∣ C+r := by
      have h' : (k:ℤ) ∣ a*(a*(C+r)) := dvd_mul_of_dvd_right (h 2) _
      rwa [← mul_assoc,← sq,ha,one_mul] at h'
    have hr' : (k:ℤ) ∣ r := by simpa using dvd_sub hx hc
    exact hg k hc (by simpa using dvd_sub hr hr') hr' (h 1)
  · change 1*(C+n+r) - (0*(n+r)+(0*s+a*(a*(C+r)))) = n
    rw [← mul_assoc a,← sq,ha]
    ring

end SharpDistanceProfilesRationalPointsSpheres
