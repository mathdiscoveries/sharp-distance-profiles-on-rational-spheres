/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Forms
public import SharpDistanceProfilesRationalPointsSpheres.Action
public import SharpDistanceProfilesRationalPointsSpheres.Directions

/-!
# Extracting a primitive null vector

Choose a positive integral height as small as possible subject to the
bound in the transformed coordinates. Division by a common factor
preserves that bound.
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

theorem null_height_ne {x : Ix d → ℝ} (hx : x ≠ 0) (hn : lorentz d x x = 0) :
    x (last d) ≠ 0 := by
  intro he
  have h : ∑ i : Fin (d+1), x i.castSucc ^ 2 = 0 := by
    simpa [lorentz,he,sq] using hn
  apply hx
  funext k
  refine Fin.lastCases he (fun i => ?_) k
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg (x i.castSucc))).mp h i (Finset.mem_univ _))

theorem extract_primitive {g : Mat d} {B : ℝ} {z : Ix d → ℤ} (hz : z ≠ 0)
    (hn : lorentz d (fun i => (z i : ℝ)) (fun i => (z i : ℝ)) = 0)
    (hb : ∀ i, |(g *ᵥ (fun k => (z k : ℝ))) i| ≤ B) :
    ∃ v : primitive d, ∀ i, |(g *ᵥ (fun k => (v.val k : ℝ))) i| ≤ B := by
  let P := fun n : ℕ => ∃ y : Ix d → ℤ, y (last d) = (n : ℤ) ∧
    future d (fun k => (y k : ℝ)) ∧ ∀ i, |(g *ᵥ (fun k => (y k : ℝ))) i| ≤ B
  have hp : ∃ n, P n := by
    have hr : (fun k => (z k : ℝ)) ≠ 0 := by
      intro h
      exact hz (funext fun k => Int.cast_eq_zero.mp (congrFun h k))
    have ht := null_height_ne hr hn
    have ht' : z (last d) ≠ 0 := by exact_mod_cast ht
    rcases lt_or_gt_of_ne ht' with h|h
    · have he : (fun k => ((-z) k : ℝ)) = -(fun k => (z k : ℝ)) := by ext; simp
      refine ⟨(-z (last d)).toNat,-z,by simp [Int.toNat_of_nonneg (neg_nonneg.mpr h.le)],?_⟩
      rw [he]
      refine ⟨⟨by simp [h],?_⟩,fun i => ?_⟩
      · simpa [lorentz] using hn
      · simpa [mulVec_neg] using hb i
    · exact ⟨(z (last d)).toNat,z,(Int.toNat_of_nonneg h.le).symm,
        ⟨Int.cast_pos.mpr h,hn⟩,hb⟩
  obtain ⟨y,hy,hyf,hyb⟩ := Nat.find_spec hp
  obtain ⟨ht,hq⟩ := (future_cast y).mp hyf
  suffices h : ∀ n : ℕ, (∀ i, (n : ℤ) ∣ y i) → n = 1 from ⟨⟨y,ht,hq,h⟩,hyb⟩
  intro n hn'
  choose u hu using hn'
  have he := hu (last d)
  have hn0 : 0 < n := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at he; omega
  have hu0 : 0 < u (last d) := pos_of_mul_pos_right (he ▸ ht) (by positivity : (0 : ℤ) ≤ n)
  have hr : (fun k => (y k : ℝ)) = (n : ℝ) • (fun k => (u k : ℝ)) := by
    funext k
    simp [hu]
  rw [hr] at hyf
  replace hyb := fun i => (show |(g *ᵥ ((n : ℝ) • (fun k => (u k : ℝ)))) i| ≤ B by rw [← hr]; exact hyb i)
  have huf : future d (fun k => (u k : ℝ)) := by
    refine ⟨Int.cast_pos.mpr hu0,?_⟩
    have h := hyf.2
    rw [form_scale,form_comm,form_scale] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by positivity))).resolve_left
      (by positivity)
  have hub (i) : |(g *ᵥ (fun k => (u k : ℝ))) i| ≤ B := by
    specialize hyb i
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hyb
    exact (le_mul_of_one_le_left (abs_nonneg _)
      (by exact_mod_cast (show 1 ≤ n from hn0) : (1 : ℝ) ≤ n)).trans hyb
  have hmin := Nat.find_min' hp (m := (u (last d)).toNat)
    ⟨u,(Int.toNat_of_nonneg hu0.le).symm,huf,hub⟩
  by_contra h
  have hlt : u (last d) < (n : ℤ) * u (last d) :=
    lt_mul_of_one_lt_left hu0 (by omega)
  omega

end SharpDistanceProfilesRationalPointsSpheres
