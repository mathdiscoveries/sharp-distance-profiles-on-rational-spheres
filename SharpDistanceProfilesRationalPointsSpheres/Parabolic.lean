/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Orientation

/-!
# Translation along a pairing layer

Translating in the null hyperplane requires one correction along the
marked ray. Compute its effect on the three pairings needed for the
null condition, orientation and primitivity.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Ix" d:max => Fin (d+2)
local notation "Mat" d:max => Matrix (Ix d) (Ix d) ℝ
local notation "ZMat" d:max => Matrix (Ix d) (Ix d) ℤ
local notation "last" d:max => Fin.last (d+1)
open Matrix
local notation "realM" => (RingHom.mapMatrix (Int.castRingHom ℝ))
local notation "realV" => (fun (z : Ix d → ℤ) (i : Ix d) => (z i : ℝ))

theorem form_add (x y z : Ix d → ℝ) :
    lorentz d (x+y) z = lorentz d x z + lorentz d y z := by
  simp only [lorentz,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  ring

theorem positive_from_pairing {x y : Ix d → ℝ} (hx : lorentz d x x = 0)
    (hy : future d y) (hp : 0 < lorentz d x y) : future d x := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin (d+1) => x i.castSucc) (fun i => y i.castSucc)
  have he (z : Ix d → ℝ) (hz : lorentz d z z = 0) :
      ∑ i : Fin (d+1), z i.castSucc ^ 2 = z (last d) ^ 2 := by
    simpa only [sq] using (sub_eq_zero.mp hz).symm
  rw [he x hx,he y hy.2,← mul_pow] at h
  refine ⟨?_,hx⟩
  by_contra! hn
  have hl := sq_le_sq.mp h
  rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hn hy.1.le)] at hl
  unfold lorentz at hp
  linarith [(abs_le.mp hl).1]

theorem translation_form {v w t : Ix d → ℝ} {b m a c : ℝ}
    (hv : future d v) (hw : future d w) (hb : 0 < b) (he : lorentz d w v = b)
    (ht : lorentz d t v = 0) (ha : a = 2*m*b)
    (hc : c = 2*m*lorentz d w t + 2*m^2*b*lorentz d t t) :
    let z := w + a • t - c • v
    lorentz d z v = b ∧ lorentz d z t = lorentz d w t + a*lorentz d t t ∧
      future d z := by
  intro z
  have h (x : Ix d → ℝ) : lorentz d z x =
      lorentz d w x + a*lorentz d t x - c*lorentz d v x := by
    unfold z
    rw [form_sub,form_add,form_scale,form_scale]
  have hz : lorentz d z v = b := by rw [h,he,ht,hv.2]; ring
  have hz' : lorentz d z t = lorentz d w t + a*lorentz d t t := by
    rw [h,form_comm v,ht]; ring
  refine ⟨hz,hz',positive_from_pairing ?_ hv (hz.symm ▸ hb)⟩
  rw [h z,form_comm w z,form_comm t z,form_comm v z,hz,hz',h w,hw.2,
    form_comm t w,form_comm v w,he,ha,hc]
  ring

theorem cast_divisor {z t : Ix d → ℤ} {n b : ℤ} (hn : ∀ i, n ∣ z i)
    (hb : lorentz d (realV z) (realV t) = b) : n ∣ b := by
  have he : z (last d)*t (last d) -
      (∑ i : Fin (d+1), z i.castSucc * t i.castSucc) = b := by
    simp only [lorentz] at hb
    exact_mod_cast hb
  rw [← he]
  exact dvd_sub (dvd_mul_of_dvd_left (hn _) _)
    (Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (hn _) _)

end SharpDistanceProfilesRationalPointsSpheres
