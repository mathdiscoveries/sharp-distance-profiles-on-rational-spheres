/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Hopf

/-!
# Primitive rays of Gaussian pairs

The parity of the third leg records which of the two possible common
divisors was removed from the Hopf coordinates.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology
local notation "GZ" => GaussianInt

/-- Scale of the coprime parametrization in the chart with third leg axial. -/
def chartScale (v : primitive 2) : ℤ := if Even (v.val 2) then 2 else 1

theorem chart_pos (v : primitive 2) : 0 < chartScale v := by
  unfold chartScale; split <;> norm_num

theorem reduced_ray {p q : GZ} (h : IsCoprime p q) :
    ∃ v : primitive 2, ∀ i, hopf p q i = chartScale v * v.val i := by
  have ht : 0 < hopf p q 3 := hopf_pos (by
    by_contra! e
    obtain ⟨a,b,h⟩ := h
    simp [e.1,e.2] at h)
  have he : hopf p q 3 = hopf p q 2 + 2*q.norm := by simp [hopf]; ring
  by_cases ho : 2 ∣ hopf p q 3
  · have hd : ∀ i, 2 ∣ hopf p q i := by
      intro i
      fin_cases i
      · exact dvd_mul_right _ _
      · exact dvd_mul_right _ _
      · change 2 ∣ hopf p q 2; omega
      · exact ho
    choose x hx using hd
    have hp : 0 < x 3 := by rw [hx] at ht; omega
    have hn := hopf_null p q
    simp only [hx,mul_pow,← Finset.mul_sum] at hn
    have hv : x ∈ primitive 2 := by
      refine ⟨hp,mul_left_cancel₀ (by norm_num : (2:ℤ)^2 ≠ 0) hn,?_⟩
      intro n hd
      have hm := hopf_divisor h (n := 2*n) fun i => by rw [hx]; exact mul_dvd_mul_left _ (hd i)
      have hm' : (n:ℤ) ∣ 1 := (mul_dvd_mul_iff_left (by norm_num : (2:ℤ) ≠ 0)).mp
        (by simpa using hm : (2:ℤ)*n ∣ 2*1)
      exact_mod_cast Nat.eq_one_of_dvd_one (by exact_mod_cast hm' : n ∣ 1)
    have hx2 : Even (x 2) := by
      have hq := hx 2
      have hr := hx 3
      change p.norm - q.norm = 2*x 2 at hq
      change p.norm + q.norm = 2*x 3 at hr
      have hh := Int.odd_iff.mp (leg_parity ⟨x,hv⟩).1
      change x 3 % 2 = 1 at hh
      have hodd : ¬ (Even (p.norm) ∧ Even (q.norm)) := by
        rintro ⟨⟨r,hr'⟩,⟨s,hs'⟩⟩
        obtain ⟨a,b,hab⟩ := h
        have hi : (1:ℤ) = a.norm * p.norm + b.norm * q.norm +
            2 * ((a*p).re * (b*q).re + (a*p).im * (b*q).im) := by
          conv_rhs =>
            lhs; lhs; rw [← Zsqrtd.norm_mul]
          conv_rhs =>
            lhs; rhs; rw [← Zsqrtd.norm_mul]
          conv_lhs => rw [← Zsqrtd.norm_one (d := -1),← hab]
          simp only [Zsqrtd.norm_def,Zsqrtd.re_add,Zsqrtd.im_add]
          ring
        rw [hr',hs'] at hi
        rw [mul_add,mul_add (Zsqrtd.norm b)] at hi
        omega
      simp only [Int.even_iff] at hodd ⊢
      omega
    refine ⟨⟨x,hv⟩,fun i => ?_⟩
    simpa [chartScale,hx2] using hx i
  · have hv : hopf p q ∈ primitive 2 := by
      refine ⟨ht,hopf_null p q,fun n hn => ?_⟩
      have hm : n ∣ 2 := by exact_mod_cast hopf_divisor h hn
      have hb := hn 3
      have hn2 := (Nat.dvd_prime Nat.prime_two).mp hm
      exact hn2.resolve_right (fun e => ho (by simpa [e] using hb))
    have hx : ¬Even (hopf p q 2) := by rw [Int.even_iff]; omega
    exact ⟨⟨_,hv⟩,fun i => by simp [chartScale,hx]⟩

end SharpDistanceProfilesRationalPointsSpheres
