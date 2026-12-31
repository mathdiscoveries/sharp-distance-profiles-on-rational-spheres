/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.HopfRay
public import SharpDistanceProfilesRationalPointsSpheres.Directions

/-!
# Coverage of the Hopf parametrization

Stereographic projection gives a pair on each prescribed ray. Removing a
Gaussian gcd does not change the direction.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology
local notation "GZ" => GaussianInt

theorem proportional_rays {v w : primitive 2} {a b : ℤ} (ha : 0 < a)
    (h : ∀ i, a*v.val i = b*w.val i) : v = w := by
  apply direction_injective
  ext i
  change (v.val i.castSucc : ℝ) / height v = (w.val i.castSucc : ℝ) / height w
  rw [div_eq_div_iff (ht_pos v).ne' (ht_pos w).ne']
  unfold height
  have he : v.val i.castSucc * w.val 3 = w.val i.castSucc * v.val 3 := by
    apply mul_left_cancel₀ ha.ne'
    linear_combination w.val 3 * h i.castSucc - w.val i.castSucc * h 3
  exact_mod_cast he

theorem hopf_surjective (v : primitive 2) :
    ∃ p q : GZ, IsCoprime p q ∧ ∀ i, hopf p q i = chartScale v * v.val i := by
  have hv : v.val 3 ^ 2 = v.val 0 ^ 2 + (v.val 1 ^ 2 + v.val 2 ^ 2) := by
    simpa only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
      using! v.property.2.1
  have ht : 0 < v.val 3 := v.property.1
  suffices hh : ∃ p q : GZ, (p ≠ 0 ∨ q ≠ 0) ∧ ∃ a : ℤ, 0 < a ∧
      ∀ i, hopf p q i = a*v.val i by
    obtain ⟨p,q,hpq,a,ha,he⟩ := hh
    obtain ⟨b,x,y,_,h,rfl,rfl⟩ := gaussian_reduce hpq
    obtain ⟨w,hw⟩ := reduced_ray h
    have eq : v = w := proportional_rays ha (b := b.norm * chartScale w) fun i => by
      rw [← he,hopf_scale,hw,mul_assoc]
    exact ⟨x,y,h,eq.symm ▸ hw⟩
  by_cases he : v.val 3 = v.val 2
  · rw [he] at hv
    have hx : v.val 0 = 0 := by nlinarith [sq_nonneg (v.val 1)]
    have hy : v.val 1 = 0 := by nlinarith [sq_nonneg (v.val 0)]
    refine ⟨(v.val 3 : GZ),0,Or.inl (by exact_mod_cast ht.ne'),v.val 3,ht,fun i => ?_⟩
    fin_cases i <;> simp [hopf,hx,hy,he]
  · let p : GZ := ⟨v.val 0,v.val 1⟩
    let q := v.val 3 - v.val 2
    have hq : 0 < q := sub_pos.mpr (lt_of_le_of_ne
      (by nlinarith [sq_nonneg (v.val 0),sq_nonneg (v.val 1)]) (Ne.symm he))
    refine ⟨p,(q : GZ),Or.inr (by exact_mod_cast hq.ne'),2*q,by positivity,fun i => ?_⟩
    fin_cases i <;> simp [hopf,Zsqrtd.norm_def,p,q] <;> nlinarith

end SharpDistanceProfilesRationalPointsSpheres
