/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Mesh
public import SharpDistanceProfilesRationalPointsSpheres.Dirichlet

/-!
# Approximation at a prescribed square root of height

Lift a spherical point to a real null vector and apply the layer mesh.
The reverse triangle inequality controls the change in the square root
of the height.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1
local notation "Ix" d:max => Fin (d+2)
local notation "Mat" d:max => Matrix (Ix d) (Ix d) ℝ
local notation "ZMat" d:max => Matrix (Ix d) (Ix d) ℤ
local notation "last" d:max => Fin.last (d+1)
open Matrix
local notation "realM" => (RingHom.mapMatrix (Int.castRingHom ℝ))
local notation "realV" => (fun (z : Ix d → ℤ) (i : Ix d) => (z i : ℝ))

theorem real_ray (z : Sphere d) (p : ℝ) :
    ∃ y : Ix d → ℝ, lorentz d y y = 0 ∧ ∀ v : primitive d,
      2*lorentz d y (realV v.val) =
        (p * Real.sqrt (height v) * dist z.val (direction v))^2 := by
  let y : Ix d → ℝ := Fin.snoc (α := fun _ => ℝ) (fun i => p^2*z.val i) (p^2)
  refine ⟨y,?_,?_⟩
  · simp only [lorentz,y,Fin.snoc_last,Fin.snoc_castSucc,← sq,mul_pow,← Finset.mul_sum,
      unit_sum z,mul_one,sub_self]
  intro v
  have he : (∑ i : Fin (d+1), y i.castSucc * (v.val i.castSucc : ℝ)) =
      p^2*(height v * (1 - dist z.val (direction v)^2/2)) := by
    rw [← chord_cross,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [y,Fin.snoc_castSucc]
    ring
  rw [mul_pow,mul_pow,Real.sq_sqrt (ht_pos v).le]
  change 2*(y (last d) * height v - _) = _
  rw [he,show y (last d) = p^2 by simp [y]]
  ring

theorem layer_chord (hN : 1 ≤ N) (A : Set (Ix d → ZMod N)) (F : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ v : primitive d, ∀ n ∈ spectrum A v, 2*(n : ℝ) ≤ F^2 →
      ∀ p : ℝ, 0 < p → ∀ z : Sphere d,
      p * Real.sqrt (height v) * dist z.val (direction v) = Real.sqrt (2*(n : ℝ)) →
      ∃ w : primitive d, allowed A w ∧
        |Real.sqrt (height w) - p| ≤ D*Real.sqrt (height v) ∧
        p * Real.sqrt (height w) * dist z.val (direction w) ≤ D := by
  obtain ⟨C,hC,h⟩ := layer_mesh d hN A
  let D := Real.sqrt C * (F^2+1)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  intro v n hn hF p hp z hz
  obtain ⟨y,hy,he⟩ := real_ray z p
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn.1)
  have hv := he v
  rw [hz,Real.sq_sqrt (by positivity)] at hv
  obtain ⟨w,hw,hq,hd⟩ := h v n hn y hy (by linarith)
  let q := Real.sqrt (height w)
  let s := Real.sqrt (height v)
  have hq0 : 0 < q := Real.sqrt_pos.mpr (ht_pos w)
  have hs : 0 < s := Real.sqrt_pos.mpr (ht_pos v)
  have hb : 1 ≤ Real.sqrt (2*(n : ℝ)) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    linarith
  have hd' : p*q*dist z.val (direction w) ≤ D := by
    rw [he w] at hd
    apply le_of_sq_le_sq _ hD.le
    unfold D
    rw [mul_pow (Real.sqrt C),Real.sq_sqrt hC.le]
    exact hd.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) hC.le)
  have hw' : q*s*dist (direction w) (direction v) = Real.sqrt (2*(n : ℝ)) := by
    rw [pairing_cast] at hq
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,mul_pow,chord_pairing,hq,Real.sq_sqrt (by positivity : 0 ≤ 2*(n : ℝ))]
    unfold q s
    rw [Real.sq_sqrt (ht_pos w).le,Real.sq_sqrt (ht_pos v).le,
      mul_div_cancel₀ _ (mul_pos (ht_pos w) (ht_pos v)).ne']
  refine ⟨w,hw,?_,hd'⟩
  change |q-p| ≤ D*s
  calc
    _ ≤ |q-p| * Real.sqrt (2*(n : ℝ)) := le_mul_of_one_le_right (abs_nonneg _) hb
    _ = |p*q*s * (dist z.val (direction v) - dist (direction w) (direction v))| := by
      rw [← abs_of_nonneg (Real.sqrt_nonneg (2*(n : ℝ))),← abs_mul]
      congr 1
      change p*s*dist z.val (direction v) = _ at hz
      linear_combination p*hw' - q*hz
    _ ≤ p*q*s * dist z.val (direction w) := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < p*q*s)]
      exact mul_le_mul_of_nonneg_left (abs_dist_sub_le _ _ _) (by positivity)
    _ ≤ D*s := by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hd' hs.le

end SharpDistanceProfilesRationalPointsSpheres
