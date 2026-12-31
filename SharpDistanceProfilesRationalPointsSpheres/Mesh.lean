/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Translate

/-!
# A uniform mesh on the real pairing layers

The translation error in the quadratic form is unchanged by the
correction along the marked ray. Comparing two null vectors turns it
into a bound for their pairing.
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

theorem layer_error {v w x z t : Ix d → ℝ} {a b c C : ℝ}
    (hv : lorentz d v v = 0) (hx : lorentz d x x = 0) (hz : lorentz d z z = 0)
    (hp : lorentz d x v = b) (hq : lorentz d z v = b)
    (ha : a ≠ 0) (he : z = w + a • t - c • v)
    (hr : let y := a⁻¹ • (x - w) - t; -lorentz d y y ≤ C) :
    2*lorentz d x z ≤ a^2*C := by
  let y := a⁻¹ • (x - w) - t
  have hy : a • y = (x-z) - c • v := by
    unfold y
    rw [smul_sub,smul_inv_smul₀ ha,he]
    abel
  have hs : -lorentz d (a • y) (a • y) ≤ a^2*C := by
    rw [form_scale,form_comm,form_scale]
    change -lorentz d y y ≤ C at hr
    nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg a)]
  have ht : lorentz d (x-z) v = 0 := by rw [form_sub,hp,hq,sub_self]
  have hu : lorentz d (x-z) (x-z) = -(2*lorentz d x z) := by
    rw [form_sub,form_comm x,form_sub,form_comm z (x-z),form_sub,hx,hz,form_comm z x]
    ring
  rw [hy,form_sub,form_comm (x-z),form_sub,hu,form_scale,form_comm v (x-z),ht,
    form_scale,form_comm v,form_sub,ht,form_scale,hv] at hs
  linarith

theorem layer_mesh (d : ℕ) (hN : 1 ≤ N) (A : Set (Ix d → ZMod N)) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : primitive d, ∀ n ∈ spectrum A v, ∀ x : Ix d → ℝ,
      lorentz d x x = 0 → lorentz d x (fun i => (v.val i : ℝ)) = n →
      ∃ u : primitive d, allowed A u ∧
        lorentz d (fun i => (u.val i : ℝ)) (fun i => (v.val i : ℝ)) = n ∧
        2*lorentz d x (fun i => (u.val i : ℝ)) ≤ C*(n : ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := uniform_rounding d
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from hN)
  refine ⟨(2*(N : ℝ))^2*C,by positivity,?_⟩
  rintro v n ⟨hn,w,hw,he⟩ x hx hp
  let a : ℝ := 2*(N : ℝ)*n
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨t,ht,hr⟩ := h v (a⁻¹ • (x - fun i => (w.val i : ℝ)))
  have hwv : pairing w v = n := by
    have hs : pairing w v = pairing v w := by simp only [pairing,mul_comm]
    exact hs.trans he
  obtain ⟨u,hu,hq,c,hc⟩ := translate_allowed hw hn hwv ht
  have hv := ((future_cast v.val).mpr ⟨v.property.1,v.property.2.1⟩).2
  have hz := ((future_cast u.val).mpr ⟨u.property.1,u.property.2.1⟩).2
  refine ⟨u,hu,hq,(layer_error hv hx hz hp hq ha.ne' hc hr).trans ?_⟩
  unfold a
  exact le_of_eq (by ring)

end SharpDistanceProfilesRationalPointsSpheres
