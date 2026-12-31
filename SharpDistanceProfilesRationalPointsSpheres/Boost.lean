/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Forms

/-!
# Rescaling a null ray

Use the reflection in a timelike line through the sum of a future null
vector and the opposite unit-height null vector. The reflection exchanges
those vectors and preserves all Lorentz pairings.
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
local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

theorem line_reflection {u : Ix d → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hu : lorentz d u u = 2*c) :
    ∃ g : Mat d, (∀ x, g *ᵥ x = (lorentz d x u / c) • u - x) ∧
      ∀ x y, lorentz d (g *ᵥ x) (g *ᵥ y) = lorentz d x y := by
  let f : (Ix d → ℝ) →ₗ[ℝ] (Ix d → ℝ) :=
    { toFun := fun x => (lorentz d x u / c) • u - x
      map_add' := by
        intro x y
        have h : lorentz d (x+y) u = lorentz d x u + lorentz d y u := by
          simp only [lorentz,Pi.add_apply,add_mul,Finset.sum_add_distrib]
          ring
        rw [h,add_div,add_smul,add_sub_add_comm]
      map_smul' := by
        intro a x
        rw [form_scale,mul_div_assoc,mul_smul,RingHom.id_apply,smul_sub] }
  refine ⟨LinearMap.toMatrix' f,fun x => LinearMap.toMatrix'_mulVec f x,?_⟩
  intro x y
  rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
  change lorentz d ((lorentz d x u / c) • u - x) ((lorentz d y u / c) • u - y) = _
  rw [form_sub,form_scale,form_comm u,form_sub,form_scale,hu,
    form_comm x (_ - y),form_sub,form_scale,form_comm y x,form_comm u x]
  field_simp
  ring

theorem unit_sum (x : Sphere d) : ∑ i, x.val i ^ 2 = 1 := by
  have hx := x.property
  simp only [EuclideanSpace.sphere_zero_eq 1 zero_le_one] at hx
  simpa only [mem_ofPred_eq,one_pow] using hx

theorem sphere_boost (x : Sphere d) {X : ℝ} (hX : 0 < X) :
    ∃ g : Mat d, (∀ z w, lorentz d (g *ᵥ z) (g *ᵥ w) = lorentz d z w) ∧
      ∀ z : Ix d → ℝ,
        (g *ᵥ z) (last d) =
          ((X^2+1) * z (last d) - (X^2-1) * ∑ i : Fin (d+1), z i.castSucc * x.val i) /
            (2*X) ∧
        ∀ i : Fin (d+1), (g *ᵥ z) i.castSucc =
          (((X+1)*z (last d) - (X-1)*∑ l : Fin (d+1), z l.castSucc * x.val l) /
            (2*X)) * ((X-1)*x.val i) - z i.castSucc := by
  let u : Ix d → ℝ := Fin.snoc (fun i => (X-1)*x.val i) (X+1)
  have hu : lorentz d u u = 2*(2*X) := by
    simp only [lorentz,u,Fin.snoc_last,Fin.snoc_castSucc,← sq,mul_pow,← Finset.mul_sum,unit_sum]
    ring
  obtain ⟨g,hg,h⟩ := line_reflection (by positivity : 2*X ≠ 0) hu
  refine ⟨g,h,?_⟩
  intro z
  have hz : lorentz d z u = (X+1)*z (last d) -
      (X-1)*∑ i : Fin (d+1), z i.castSucc * x.val i := by
    simp only [lorentz,u,Fin.snoc_last,Fin.snoc_castSucc,Finset.mul_sum]
    rw [mul_comm (X+1)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hg,hz]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,u,Fin.snoc_last,Fin.snoc_castSucc]
  refine ⟨?_,fun _ => trivial⟩
  field_simp
  ring

theorem normalized_ray (v : primitive d) :
    ∃ g : Mat d, (∀ z w, lorentz d (g *ᵥ z) (g *ᵥ w) = lorentz d z w) ∧
      (g *ᵥ (fun i => (v.val i : ℝ))) (last d) = 1 := by
  let x : Sphere d := ⟨direction v,direction_sphere v⟩
  have hv := ht_pos v
  obtain ⟨g,hg,h⟩ := sphere_boost x hv
  refine ⟨g,hg,?_⟩
  have hs : ∑ i : Fin (d+1), (v.val i.castSucc : ℝ) * x.val i = height v := by
    calc
      _ = ∑ i : Fin (d+1), height v * x.val i ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        change _ * ((v.val i.castSucc : ℝ)/height v) =
          height v * ((v.val i.castSucc : ℝ)/height v)^2
        field_simp
      _ = height v := by rw [← Finset.mul_sum,unit_sum,mul_one]
  rw [(h _).1,hs]
  change ((height v ^ 2 + 1) * height v - (height v ^ 2 - 1)*height v) / (2*height v) = 1
  field_simp
  ring

end SharpDistanceProfilesRationalPointsSpheres
