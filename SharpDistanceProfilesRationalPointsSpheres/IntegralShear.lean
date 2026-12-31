/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.AxisBoost

/-!
# Realizing the two-leg shear in the integral group

Squaring the transformation with half the parameter fixes the determinant
sign. The fixed null ray gives time orientation.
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
open scoped Topology
local notation "axis" d:max => Fin.castSucc (Fin.last d)

theorem integral_shear (i k : Fin 3) (hik : i ≠ k) (m : ℤ) :
    ∃ g ∈ gamma 2 1, ∀ v w : primitive 2,
      g *ᵥ (fun b => (v.val b : ℝ)) = (fun b => (w.val b : ℝ)) →
        w.val i.castSucc = v.val i.castSucc + 2*m*(v.val 3-v.val k.castSucc) ∧
        w.val k.castSucc = v.val k.castSucc +
          (2*m*v.val i.castSucc + 2*m^2*(v.val 3-v.val k.castSucc)) := by
  let P (t : ℝ) : Mat 2 := Matrix.of fun a b =>
    (1 : Mat 2) a b +
    (if a = i.castSucc then 2*t*((1 : Mat 2) 3 b - (1 : Mat 2) k.castSucc b) else 0) +
    (if a = k.castSucc ∨ a = 3 then
      2*t*(1 : Mat 2) i.castSucc b + 2*t^2*((1 : Mat 2) 3 b - (1 : Mat 2) k.castSucc b) else 0)
  have he (t : ℝ) (x : Fin 4 → ℝ) (a : Fin 4) :
      (P t *ᵥ x) a = x a +
        (if a = i.castSucc then 2*t*(x 3 - x k.castSucc) else 0) +
        (if a = k.castSucc ∨ a = 3 then
          2*t*x i.castSucc + 2*t^2*(x 3 - x k.castSucc) else 0) := by
    simp only [P,mulVec,dotProduct,of_apply,add_mul,ite_mul,zero_mul,sub_mul,
      mul_assoc,Finset.sum_add_distrib,← Finset.ite_sum_zero,← Finset.mul_sum,
      Finset.sum_sub_distrib]
    simp [Matrix.one_apply,ite_mul]
  have hform (t : ℝ) (x y : Fin 4 → ℝ) :
      lorentz 2 (P t *ᵥ x) (P t *ᵥ y) = lorentz 2 x y := by
    fin_cases i <;> fin_cases k <;> first | exact (hik rfl).elim |
      (norm_num [lorentz,he,Fin.sum_univ_succ,Fin.castSucc,Fin.last]; ring)
  have hs : P m = P (m/2) * P (m/2) := by
    have aux (x : Fin 4 → ℝ) : P m *ᵥ x = (P (m/2) * P (m/2)) *ᵥ x := by
      rw [← mulVec_mulVec]
      funext a
      have hi : i.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last i
      have hk : k.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last k
      simp only [he,hi,hk,Ne.symm hi,Ne.symm hk,Fin.castSucc_inj,hik,Ne.symm hik,
        false_or,or_true,true_or,ite_false,ite_true]
      split_ifs <;> ring
    ext a b
    simpa only [mulVec_single_one,Matrix.col_apply] using congrFun (aux (Pi.single b 1)) a
  have hd : (P m).det = 1 := by
    rw [hs,det_mul,← sq,← sq_abs,form_det (hform _),one_pow]
  let u : Fin 4 → ℝ := Fin.snoc (α := fun _ => ℝ) (fun a => if a = k then 1 else 0) 1
  have hu : future 2 u := by
    have hh : u (Fin.last 3) = 1 := Fin.snoc_last ..
    simp only [future,lorentz,hh]
    simp [u]
  have he' : P m *ᵥ u = u := by
    funext a
    rw [he]
    have hh : u 3 = 1 := Fin.snoc_last ..
    simp [hh,show u k.castSucc = 1 by simp [u],show u i.castSucc = 0 by simp [u,hik]]
  refine ⟨P m,⟨⟨hd,hform _,time_orientation (hform _) hu (he'.symm ▸ hu)⟩,?_⟩,?_⟩
  · intro a b
    let I := (1 : ZMat 2)
    refine ⟨I a b + (if a = i.castSucc then 2*m*(I 3 b - I k.castSucc b) else 0) +
      (if a = k.castSucc ∨ a = 3 then
        2*m*I i.castSucc b + 2*m^2*(I 3 b - I k.castSucc b) else 0),?_,Subsingleton.elim _ _⟩
    simp [P,I,Matrix.one_apply]
  · intro v w h
    have hi : i.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last i
    have hk : k.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last k
    have h₁ := (congrFun h i.castSucc).symm
    have h₂ := (congrFun h k.castSucc).symm
    simp [he,hik,Ne.symm hik,hi,hk] at h₁ h₂
    exact_mod_cast And.intro h₁ h₂

end SharpDistanceProfilesRationalPointsSpheres
