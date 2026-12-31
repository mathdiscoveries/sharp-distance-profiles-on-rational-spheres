/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.BaseFrame

/-!
# Descent to an axis

Each reflection lowers the height at a nonpolar center. Reversing the
descent interchanges the transverse columns to keep the required parities.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Z₄" => (Fin 4 → ℤ)
local notation "Q₄" => (fun x y : Z₄ => x 3 * y 3 - (x 0 * y 0 + (x 1 * y 1 + x 2 * y 2)))

theorem adapted_frame (v : primitive 2) (h0 : v.val 0 % 2 = 0) (h1 : v.val 1 % 2 = 0) :
    ∃ t u w : Z₄,
      (∀ i, t i % 2 = ![1,0,0,1] i) ∧
      (∀ i, u i % 2 = ![1,0,1,1] i) ∧
      (∀ i, w i % 2 = ![0,1,0,0] i) ∧
      ∀ C n r s : ℤ, 0 < n → r^2+s^2 = 2*n*C →
        (∀ k : ℕ, (k:ℤ) ∣ C → (k:ℤ) ∣ n → (k:ℤ) ∣ r → (k:ℤ) ∣ s → k = 1) →
        let z := C • v.val + n • t + r • u + s • w
        z ∈ primitive 2 ∧ Q₄ v.val z = n := by
  induction v using WellFounded.induction (measure (fun x : primitive 2 => (x.val 3).toNat)).wf
  rename_i v ih
  by_cases h : v.val 3 ≥ |v.val 0| + |v.val 1| + |v.val 2|
  · obtain ⟨a,ha,hv⟩ := small_axis v h0 h1 h
    exact axis_frame v ha hv
  have hs (x : ℤ) : ∃ a : ℤ, a^2 = 1 ∧ a*x = |x| := by
    rcases le_total x 0 with h|h
    · exact ⟨-1,by decide,by rw [abs_of_nonpos h,neg_one_mul]⟩
    · exact ⟨1,by decide,by rw [abs_of_nonneg h,one_mul]⟩
  obtain ⟨a,ha,hx⟩ := hs (v.val 0)
  obtain ⟨b,hb,hy⟩ := hs (v.val 1)
  obtain ⟨c,hc,hz⟩ := hs (v.val 2)
  obtain ⟨F,hi,hq,hf,hp,ht⟩ := signed_reflection a b c ha hb hc
  let v' : primitive 2 := ⟨F v.val,hp _ v.property⟩
  have hl : v'.val 3 < v.val 3 := by
    change F v.val 3 < v.val 3
    rw [ht,hx,hy,hz]
    omega
  have hm : v'.val 0 % 2 = 0 ∧ v'.val 1 % 2 = 0 := by
    have h3 := Int.odd_iff.mp (leg_parity v).1
    have h3' := Int.odd_iff.mp (leg_parity v').1
    change F v.val 3 % 2 = 1 at h3'
    change F v.val 0 % 2 = 0 ∧ F v.val 1 % 2 = 0
    rw [hf] at h3'
    rw [hf,hf]
    omega
  have dec : (measure (fun x : primitive 2 => (x.val 3).toNat)).rel v' v := by
    change (v'.val 3).toNat < (v.val 3).toNat
    have : 0 < v'.val 3 := v'.property.1
    omega
  obtain ⟨t,u,w,ht',hu,hw,hg⟩ := ih v' dec hm.1 hm.2
  refine ⟨F t,F w,F u,?_,?_,?_,?_⟩
  · intro i
    rw [hf]
    have ht0 := ht' 0
    have ht1 := ht' 1
    have ht2 := ht' 2
    have ht3 := ht' 3
    have hti := ht' i
    norm_num at ht0 ht1 ht2 ht3
    omega
  · intro i
    rw [hf]
    have hw0 := hw 0
    have hw1 := hw 1
    have hw2 := hw 2
    have hw3 := hw 3
    fin_cases i <;> norm_num at hw0 hw1 hw2 hw3 ⊢ <;> omega
  · intro i
    rw [hf]
    have hu0 := hu 0
    have hu1 := hu 1
    have hu2 := hu 2
    have hu3 := hu 3
    fin_cases i <;> norm_num at hu0 hu1 hu2 hu3 ⊢ <;> omega
  intro C n r s hn he hk
  have H := hg C n s r hn (by rwa [add_comm]) (fun k a b c e => hk k a b e c)
  let z := C • v'.val + n • t + s • u + r • w
  have hq' := hq v'.val z
  have hv' : F v'.val = v.val := hi v.val
  rw [hv'] at hq'
  have hF : F z = C • v.val + n • F t + r • F w + s • F u := by
    simp only [z,map_add,map_smul,hv']
    abel
  dsimp only
  rw [← hF]
  exact ⟨hp z H.1,hq'.trans H.2⟩

end SharpDistanceProfilesRationalPointsSpheres
