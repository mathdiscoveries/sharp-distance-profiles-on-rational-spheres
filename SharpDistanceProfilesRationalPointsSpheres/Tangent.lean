/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.FiniteOrbits

/-!
# Rounding in a null hyperplane

Round spatial coordinates to multiples of the marked height and
recover the time coordinate by orthogonality. The invariant quadratic
error has a uniform upper bound after transporting the construction
from finitely many representatives.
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

theorem round_spatial (v : primitive d) (x : Ix d → ℝ) :
    ∃ z : Ix d → ℤ, lorentz d (realV z) (realV v.val) = 0 ∧
      -lorentz d (x - realV z) (x - realV z) ≤ (d+1 : ℝ) * height v ^ 2 := by
  let a := fun i : Fin (d+1) => ⌊x i.castSucc / height v⌋
  let z : Ix d → ℤ := Fin.snoc (α := fun _ => ℤ)
    (fun i => v.val (last d) * a i) (∑ i, a i * v.val i.castSucc)
  refine ⟨z,?_,?_⟩
  · simp only [lorentz,z,Fin.snoc_last,Fin.snoc_castSucc,Int.cast_sum,Int.cast_mul]
    rw [sub_eq_zero,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h (i : Fin (d+1)) :
      ((x - realV z) i.castSucc)^2 ≤ height v ^ 2 := by
    have hp := ht_pos v
    have hl := (le_div_iff₀ hp).mp (Int.floor_le (x i.castSucc / height v))
    have hu := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x i.castSucc / height v))
    simp only [Pi.sub_apply,z,Fin.snoc_castSucc,Int.cast_mul]
    change (x i.castSucc - height v * (a i : ℝ)) ^ 2 ≤ _
    unfold a
    apply (sq_le_sq₀ (by linarith) hp.le).mpr
    linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one] at hs
  unfold lorentz
  simp only [← sq]
  exact (neg_sub _ _).le.trans ((sub_le_self _ (sq_nonneg _)).trans hs)

theorem uniform_rounding (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : primitive d, ∀ x : Ix d → ℝ,
      ∃ z : Ix d → ℤ, lorentz d (fun k => (z k : ℝ)) (fun k => (v.val k : ℝ)) = 0 ∧
        -lorentz d (x - fun k => (z k : ℝ)) (x - fun k => (z k : ℝ)) ≤ C := by
  let f := orbit (d := d) 1
  let u := fun i : range f => i.property.choose
  have : Finite (range f) := (finite_orbits d (N := 1) le_rfl).to_subtype
  obtain ⟨C,hC⟩ := (finite_range fun i => (d+1 : ℝ)*height (u i)^2).bddAbove
  refine ⟨max 1 C,lt_max_of_lt_left zero_lt_one,?_⟩
  intro v x
  let i : range f := ⟨_,mem_range_self v⟩
  have hv : v ∈ f (u i) := by
    rw [show f (u i) = f v from i.property.choose_spec]
    exact ⟨1,gamma_one d 1,one_mulVec _⟩
  obtain ⟨g,hg,he⟩ := hv
  obtain ⟨M,hM,_,_⟩ := integral_motion hg
  obtain ⟨z,hz,h⟩ := round_spatial (u i) (g.adjugate *ᵥ x)
  have hc : (fun k => ((M *ᵥ z) k : ℝ)) = g *ᵥ (fun k => (z k : ℝ)) := by
    rw [← hM]
    exact funext fun k => (Int.castRingHom ℝ).map_mulVec M z k
  refine ⟨M *ᵥ z,?_,?_⟩
  · rw [hc,← he,hg.1.2.1]
    exact hz
  rw [hc]
  have hh := hg.1.2.1 (g.adjugate *ᵥ x - fun k => (z k : ℝ))
    (g.adjugate *ᵥ x - fun k => (z k : ℝ))
  rw [mulVec_sub,mulVec_mulVec,mul_adjugate,hg.1.1,one_smul,one_mulVec] at hh
  rw [hh]
  exact h.trans ((hC (mem_range_self i)).trans (le_max_right _ _))

end SharpDistanceProfilesRationalPointsSpheres
