/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.LegNecessity

/-!
# Integral reflections in four variables

A signed normal with all entries of absolute value one has Lorentz
norm minus two. The integral reflection preserves the future null cone
and changes each bit of the input by the parity of its coordinate sum.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Z₄" => (Fin 4 → ℤ)
local notation "Q₄" => (fun x y : Z₄ => x 3 * y 3 - (x 0 * y 0 + (x 1 * y 1 + x 2 * y 2)))

theorem signed_bound (x y z h : ℤ) (hp : 0 < h) (he : h^2 = x^2 + (y^2+z^2)) :
    x + y + z < 2*h := by
  have hs : (x+y+z)^2 ≤ 3*h^2 := by
    nlinarith [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]
  nlinarith

theorem signed_reflection (a b c : ℤ) (ha : a^2 = 1) (hb : b^2 = 1) (hc : c^2 = 1) :
    ∃ F : Z₄ →ₗ[ℤ] Z₄, Function.Involutive F ∧
      (∀ x y, Q₄ (F x) (F y) = Q₄ x y) ∧
      (∀ x : Z₄, ∀ i, F x i % 2 = (x i + x 0 + x 1 + x 2 + x 3) % 2) ∧
      (∀ x ∈ primitive 2, F x ∈ primitive 2) ∧
      ∀ x, F x 3 = 2*x 3 - (a*x 0 + b*x 1 + c*x 2) := by
  let m : Z₄ := ![a,b,c,1]
  let D : Z₄ →ₗ[ℤ] ℤ := {
    toFun := fun x => Q₄ m x
    map_add' := by intros; simp only [Pi.add_apply]; ring
    map_smul' := by intros; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
  let F : Z₄ →ₗ[ℤ] Z₄ := LinearMap.id + D.smulRight m
  have hF (x : Z₄) (i : Fin 4) : F x i = x i + D x * m i := rfl
  have hD (x : Z₄) : D x = x 3 - (a*x 0 + b*x 1 + c*x 2) := by
    change 1*x 3 - (a*x 0 + (b*x 1 + c*x 2)) = _
    ring
  have hdm : D m = -2 := by
    rw [hD]
    change 1 - (a*a + b*b + c*c) = _
    nlinarith
  have hinv : Function.Involutive F := by
    intro x
    change F x + D (x + D x • m) • m = x
    rw [map_add,map_smul,hdm,smul_eq_mul,show D x + D x * -2 = -(D x) by ring,neg_smul]
    exact add_neg_cancel_right x (D x • m)
  have hq (x y : Z₄) : Q₄ (F x) (F y) = Q₄ x y := by
    have hm : Q₄ m m = -2 := hdm
    have h1 : Q₄ m x = D x := rfl
    have h2 : Q₄ m y = D y := rfl
    dsimp only at hm h1 h2 ⊢
    simp only [hF]
    linear_combination D x * D y * hm + D y * h1 + D x * h2
  have hh (x : Z₄) : F x 3 = 2*x 3 - (a*x 0 + b*x 1 + c*x 2) := by
    rw [hF,hD,show m 3 = 1 from rfl]
    ring
  refine ⟨F,hinv,hq,?_,?_,hh⟩
  · have ho (t : ℤ) (h : t^2 = 1) : t % 2 = 1 := by
      have := sq_eq_one_iff.mp h
      omega
    intro x i
    have hm : m i % 2 = 1 := by
      fin_cases i
      · exact ho a ha
      · exact ho b hb
      · exact ho c hc
      · rfl
    have hx (u v : ℤ) (hv : v%2 = 1) : (v*u)%2 = u%2 := by
      rw [Int.mul_emod,hv,one_mul,Int.emod_emod]
    rw [hF,mul_comm (D x),hD]
    have := hx (x 3 - (a*x 0 + b*x 1 + c*x 2)) _ hm
    have h1 := hx (x 0) a (ho a ha)
    have h2 := hx (x 1) b (ho b hb)
    have h3 := hx (x 2) c (ho c hc)
    omega
  · intro x hx
    have hn := null_three ⟨x,hx⟩
    change x 3 ^ 2 = x 0 ^ 2 + (x 1 ^ 2 + x 2 ^ 2) at hn
    refine ⟨?_,?_,?_⟩
    · change 0 < F x 3
      rw [hh,sub_pos]
      apply signed_bound _ _ _ _ hx.1
      rw [mul_pow,mul_pow,mul_pow,ha,hb,hc,one_mul,one_mul,one_mul]
      exact hn
    · have h := hq x x
      dsimp only at h
      simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
      change F x 3 ^ 2 = F x 0 ^ 2 + (F x 1 ^ 2 + F x 2 ^ 2)
      nlinarith
    · intro n h
      apply hx.2.2 n
      intro i
      have hd : (n:ℤ) ∣ D (F x) := by
        rw [hD]
        exact dvd_sub (h 3) (dvd_add (dvd_add (dvd_mul_of_dvd_right (h 0) _)
          (dvd_mul_of_dvd_right (h 1) _)) (dvd_mul_of_dvd_right (h 2) _))
      rw [← hinv x,hF]
      exact dvd_add (h i) (dvd_mul_of_dvd_left hd _)

end SharpDistanceProfilesRationalPointsSpheres
