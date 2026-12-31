/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Congruence
public import SharpDistanceProfilesRationalPointsSpheres.Orientation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Recovering the orbit from a marked frame

Equal Gram matrices identify the forms on the two frames. Pairings
with the marked vectors determine their images by nondegeneracy.
Congruence and time orientation then give the required group element.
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

theorem frame_surjective {M : ZMat d} (hm : M.det ≠ 0) :
    Function.Surjective (realM M).mulVec := by
  apply mulVec_surjective_iff_isUnit.mpr
  apply mulVec_injective_iff_isUnit.mp
  apply mulVec_injective_of_det_ne_zero
  rw [← (Int.castRingHom ℝ).map_det]
  exact Int.cast_ne_zero.mpr hm

theorem identify_mark {M : Mat d} {x y : Ix d → ℝ}
    (hm : Function.Surjective M.mulVec)
    (he : ∀ i, lorentz d (M.col i) x = lorentz d (M.col i) y) : x = y := by
  obtain ⟨J,hj,hJ⟩ := form_matrix d
  apply mulVec_injective_of_det_ne_zero hj
  have hi : Mᵀ *ᵥ (J *ᵥ x) = Mᵀ *ᵥ (J *ᵥ y) := by
    funext i
    have h := he i
    rw [hJ,hJ] at h
    exact h
  funext i
  obtain ⟨z,hz⟩ := hm (Pi.single i 1)
  have h := congrArg (fun w => z ⬝ᵥ w) hi
  rw [dotProduct_mulVec z,dotProduct_mulVec z,vecMul_transpose,hz,
    single_dotProduct,single_dotProduct,one_mul,one_mul] at h
  exact h

theorem matched_motion {M P : ZMat d} {v w : primitive d} {U : ℕ}
    (hm : M.det ≠ 0) (hd : P.det = M.det) (hu : (N : ℤ)*M.det ∣ (U : ℤ))
    (he : ∀ i j, (M i j : ZMod U) = (P i j : ZMod U))
    (hf : ∀ i j, lorentz d ((realM M).col i) ((realM M).col j) =
      lorentz d ((realM P).col i) ((realM P).col j))
    (hv : ∀ i, lorentz d ((realM M).col i) (realV v.val) =
      lorentz d ((realM P).col i) (realV w.val)) :
    ∃ g ∈ gamma d N, g * realM M = realM P ∧ g *ᵥ realV v.val = realV w.val := by
  obtain ⟨Q,hQ,hdet,hz⟩ := frame_congruence hm hd hu he
  have hp : realM Q * realM M = realM P := by rw [← map_mul,hQ]
  have hg : ∀ x y, lorentz d (realM Q *ᵥ x) (realM Q *ᵥ y) = lorentz d x y := by
    intro x y
    obtain ⟨a,rfl⟩ := frame_surjective hm x
    obtain ⟨b,rfl⟩ := frame_surjective hm y
    rw [mulVec_mulVec,mulVec_mulVec,hp]
    exact (equal_column_forms hf a b).symm
  have hi : realM Q *ᵥ realV v.val = realV w.val := by
    apply identify_mark (frame_surjective (show P.det ≠ 0 by rw [hd]; exact hm))
    intro i
    rw [← hv i,← hp]
    exact hg ((realM M).col i) _
  have ht := (future_cast v.val).mpr ⟨v.property.1,v.property.2.1⟩
  have hw : future d (realM Q *ᵥ realV v.val) := by
    rw [hi]
    exact (future_cast w.val).mpr ⟨w.property.1,w.property.2.1⟩
  have hq : realM Q ∈ motions d :=
    ⟨by rw [← (Int.castRingHom ℝ).map_det,hdet,map_one], hg, time_orientation hg ht hw⟩
  exact ⟨_,gamma_of_cast hq hz,hp,hi⟩

theorem matched_orbit {M P : ZMat d} {v w : primitive d} {U : ℕ}
    (hm : M.det ≠ 0) (hd : P.det = M.det) (hu : (N : ℤ)*M.det ∣ (U : ℤ))
    (he : ∀ i j, (M i j : ZMod U) = (P i j : ZMod U))
    (hf : ∀ i j, lorentz d ((realM M).col i) ((realM M).col j) =
      lorentz d ((realM P).col i) ((realM P).col j))
    (hv : ∀ i, lorentz d ((realM M).col i) (realV v.val) =
      lorentz d ((realM P).col i) (realV w.val)) :
    orbit N v = orbit N w := by
  obtain ⟨g,hg,_,hi⟩ := matched_motion hm hd hu he hf hv
  have h : w ∈ orbit N v := ⟨g,hg,hi⟩
  exact Subset.antisymm (orbit_subset (orbit_back h)) (orbit_subset h)

end SharpDistanceProfilesRationalPointsSpheres
