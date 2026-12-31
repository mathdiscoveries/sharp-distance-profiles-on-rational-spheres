/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.HopfCover

/-!
# Fibers over primitive rays

Fix one coprime representative for each vector. Every pair over that
vector is a unique Gaussian multiple of this representative.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology
local notation "GZ" => GaussianInt

theorem hopf_multiple {p q x y : GZ} (h : IsCoprime x y)
    (he : ∀ i, hopf p q i = hopf x y i) :
    ∃ a : GZ, p = a*x ∧ q = a*y := by
  have hh : p * star q = x * star y := by
    have ha : 2 * (p * star q).re = 2 * (x * star y).re := he 0
    have hb : 2 * (p * star q).im = 2 * (x * star y).im := he 1
    ext <;> omega
  have hs : p.norm - q.norm = x.norm - y.norm := he 2
  have ht : p.norm + q.norm = x.norm + y.norm := he 3
  have hxy : p*y = q*x := by
    by_cases hq : q = 0
    · have hy : y = 0 := GaussianInt.norm_eq_zero.mp (by rw [hq,Zsqrtd.norm_zero] at hs ht; omega)
      simp [hq,hy]
    apply mul_right_cancel₀ (star_ne_zero.mpr hq)
    calc
      _ = (p * star q) * y := by ring
      _ = x * (y.norm : GZ) := by rw [hh,Zsqrtd.norm_eq_mul_conj]; ring
      _ = _ := by rw [show y.norm = q.norm by omega,Zsqrtd.norm_eq_mul_conj]; ring
  obtain ⟨a,b,hab⟩ := h
  refine ⟨a*p+b*q,?_,?_⟩
  · linear_combination -p * hab + b * hxy
  · linear_combination -q * hab - a * hxy

theorem gaussian_pair_equiv :
    ∃ f : ({a : GZ // a ≠ 0} × primitive 2) ≃ {z : GZ × GZ // z ≠ 0},
      ∀ a v, ((f (a,v)).val.1.norm : ℝ) + (f (a,v)).val.2.norm =
        (a.val.norm : ℝ) * (chartScale v : ℝ) * height v := by
  choose x y hc hv using hopf_surjective
  have H (a : {a : GZ // a ≠ 0}) (v : primitive 2) (i) :
      hopf (a.val*x v) (a.val*y v) i = a.val.norm * chartScale v * v.val i := by
    rw [hopf_scale,hv,mul_assoc]
  have ne (a : {a : GZ // a ≠ 0}) (v : primitive 2) : (a.val*x v,a.val*y v) ≠ 0 := by
    intro he
    have h := H a v 3
    rw [show a.val*x v = 0 from congrArg Prod.fst he,
      show a.val*y v = 0 from congrArg Prod.snd he] at h
    exact (mul_pos (mul_pos (GaussianInt.norm_pos.mpr a.property) (chart_pos v))
      (show 0 < v.val 3 from v.property.1)).ne (by simpa [hopf] using h)
  let f : ({a : GZ // a ≠ 0} × primitive 2) → {z : GZ × GZ // z ≠ 0} :=
    fun ⟨a,v⟩ => ⟨_,ne a v⟩
  have hinj : Function.Injective f := by
    rintro ⟨a,v⟩ ⟨b,w⟩ e
    have h₁ : a.val*x v = b.val*x w := congrArg (fun z => z.val.1) e
    have h₂ : a.val*y v = b.val*y w := congrArg (fun z => z.val.2) e
    have eq : v = w := proportional_rays
      (mul_pos (GaussianInt.norm_pos.mpr a.property) (chart_pos v))
      (b := b.val.norm * chartScale w) fun i => by rw [← H,← H,h₁,h₂]
    subst w
    obtain ⟨r,s,h⟩ := hc v
    have ha : a.val = b.val := by
      linear_combination r*h₁ + s*h₂ - (a.val-b.val)*h
    rw [Subtype.ext ha]
  have hsur : Function.Surjective f := by
    rintro ⟨⟨p,q⟩,hpq⟩
    obtain ⟨a,r,s,ha,hrs,rfl,rfl⟩ := gaussian_reduce
      (show p ≠ 0 ∨ q ≠ 0 by by_contra! he; exact hpq (by rw [he.1,he.2]; rfl))
    obtain ⟨v,he⟩ := reduced_ray hrs
    obtain ⟨b,hb,hb'⟩ := hopf_multiple (hc v) (fun i => (he i).trans (hv v i).symm)
    have hn : a*b ≠ 0 := by
      intro h
      apply hpq
      rw [hb,hb',← mul_assoc,← mul_assoc,h,zero_mul,zero_mul]
      rfl
    refine ⟨(⟨a*b,hn⟩,v),Subtype.ext ?_⟩
    change (a*b*x v,a*b*y v) = (a*r,a*s)
    rw [hb,hb',mul_assoc,mul_assoc]
  refine ⟨Equiv.ofBijective f ⟨hinj,hsur⟩,fun a v => ?_⟩
  have hr : (a.val*x v).norm + (a.val*y v).norm = a.val.norm * chartScale v * v.val 3 :=
    H a v 3
  unfold height
  exact_mod_cast hr

end SharpDistanceProfilesRationalPointsSpheres
