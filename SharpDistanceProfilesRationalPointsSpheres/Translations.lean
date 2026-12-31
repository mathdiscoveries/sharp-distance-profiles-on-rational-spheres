/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.LightAxes

/-!
# Translations fixing a light ray

The quadratic correction in the second light coordinate preserves the
form. Halving the translation parameter provides a determinant certificate.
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
local notation "G" d:max => (motions d)
local notation "e₀" d:max => (Pi.single (last d) 1 : Ix d → ℝ)

local notation "Q" d:max N:max => Quotient (cosetRel d N)
local notation "π₀" d:max N:max => Quotient.mk (cosetRel d N)

local notation "trn" i:max => Fin.castSucc (Fin.castSucc i)
local notation "Vec" d:max => (Ix d → ℝ)
local notation "u₊" d:max => ((e₀ d) + Pi.single (axis d) 1 : Vec d)
local notation "u₋" d:max => ((e₀ d) - Pi.single (axis d) 1 : Vec d)

theorem minus_translations (d : ℕ) :
    ∃ p : (Fin d → ℝ) → G d, ∀ (v : Fin d → ℝ) (x : Vec d),
      forward ((p v).val *ᵥ x) = forward x ∧
      backward ((p v).val *ᵥ x) = backward x +
        (∑ i : Fin d, v i * (x (trn i) + forward x * v i)) ∧
      ∀ i : Fin d, ((p v).val *ᵥ x) (trn i) = x (trn i) + 2 * forward x * v i := by
  obtain ⟨U,W,hU,hW⟩ := light_projections d
  let z : Fin d → Vec d →ₗ[ℝ] ℝ := fun i => LinearMap.proj (trn i)
  choose P h using fun v : Fin d → ℝ => light_linear U
    (W + ∑ i, v i • (z i + v i • U)) (fun i => z i + (2*v i) • U)
  have he (v : Fin d → ℝ) (x : Vec d) :
      forward (P v *ᵥ x) = forward x ∧
      backward (P v *ᵥ x) = backward x +
        (∑ i : Fin d, v i * (x (trn i) + forward x * v i)) ∧
      ∀ i : Fin d, (P v *ᵥ x) (trn i) = x (trn i) + 2 * forward x * v i := by
    simp only [(h v x).1,(h v x).2.1,(h v x).2.2,LinearMap.add_apply,
      LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,hW,hU,z,LinearMap.proj_apply]
    simp [mul_comm,mul_assoc]
  have hf (v : Fin d → ℝ) (x y : Vec d) :
      lorentz d (P v *ᵥ x) (P v *ᵥ y) = lorentz d x y := by
    obtain ⟨a,b,c⟩ := he v x
    obtain ⟨e,f,g⟩ := he v y
    simp only [light_form,a,b,c,e,f,g]
    rw [mul_add (forward x),add_mul (backward x),Finset.mul_sum,Finset.sum_mul]
    apply sub_eq_iff_eq_add.mpr
    have hj : (∑ i : Fin d, (x (trn i) + 2 * forward x * v i) * (y (trn i) + 2 * forward y * v i)) =
        (∑ i : Fin d, x (trn i) * y (trn i)) +
        2 * (∑ i : Fin d, forward x * (v i * (y (trn i) + forward y * v i))) +
        2 * (∑ i : Fin d, v i * (x (trn i) + forward x * v i) * forward y) := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intros; ring
    rw [hj]; ring
  have hm (v : Fin d → ℝ) : P v ∈ motions d := by
    let w := fun i => v i / 2
    have hs : P v = P w * P w := by
      have aux (x : Vec d) : P v *ᵥ x = (P w * P w) *ᵥ x := by
        rw [← mulVec_mulVec]
        obtain ⟨a,b,c⟩ := he w x
        apply light_ext
        · rw [(he v x).1,(he w _).1,a]
        · simp only [(he v x).2.1,(he w (P w *ᵥ x)).2.1,a,b,c,add_assoc]
          rw [← Finset.sum_add_distrib]
          congr 1
          apply Finset.sum_congr rfl
          intros; unfold w; ring
        · intro i
          rw [(he v x).2.2,(he w _).2.2,a,c]; unfold w; ring
      ext i j
      simpa using congrFun (aux (Pi.single j 1)) i
    have he' : P v *ᵥ (u₋ d) = u₋ d := by
      obtain ⟨a,b,c⟩ := minus_coordinates d
      obtain ⟨e,f,g⟩ := he v (u₋ d)
      apply light_ext e <;> simp [a,c,f,g]
    refine ⟨?_,hf v,time_orientation (hf v) (minus_future d) (he'.symm ▸ minus_future d)⟩
    rw [hs,det_mul,← sq,← sq_abs,form_det (hf _),one_pow]
  exact ⟨fun v => ⟨P v,hm v⟩,he⟩

end SharpDistanceProfilesRationalPointsSpheres
