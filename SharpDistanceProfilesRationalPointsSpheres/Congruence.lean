/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Action

/-!
# Congruence of changes of integral frame

For a frame of determinant D, a change in its entries divisible by
N times D gives a change of frame congruent to the identity modulo N.
Equal determinants force that change to have determinant one.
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

theorem gamma_of_cast {M : ZMat d}
    (hg : realM M ∈ motions d) (hz : (Int.castRingHom (ZMod N)).mapMatrix M = 1) :
    realM M ∈ gamma d N := by
  refine ⟨hg,fun i j => ⟨M i j,rfl,?_⟩⟩
  exact (congrFun (congrFun hz i) j).trans Matrix.one_apply

theorem gamma_mul {g h : Mat d} (hg : g ∈ gamma d N) (hh : h ∈ gamma d N) :
    g * h ∈ gamma d N := by
  obtain ⟨P,hP,hP',_⟩ := integral_motion hg
  obtain ⟨Q,hQ,hQ',_⟩ := integral_motion hh
  have he : realM (P*Q) = g*h := by rw [map_mul,hP,hQ]
  rw [← he]
  apply gamma_of_cast
  · rw [he]
    refine ⟨by rw [det_mul,hg.1.1,hh.1.1,one_mul],?_,?_⟩
    · intro x y
      rw [← mulVec_mulVec,← mulVec_mulVec,hg.1.2.1,hh.1.2.1]
    · intro x
      rw [← mulVec_mulVec,hg.1.2.2,hh.1.2.2]
  · rw [map_mul,hP',hQ',one_mul]

theorem orbit_subset {v w : primitive d} (h : w ∈ orbit N v) : orbit N w ⊆ orbit N v := by
  obtain ⟨g,hg,he⟩ := h
  rintro z ⟨b,hb,he'⟩
  exact ⟨_,gamma_mul hb hg,by rw [← mulVec_mulVec,he,he']⟩

theorem frame_congruence {M P : ZMat d} {U : ℕ} (hm : M.det ≠ 0)
    (hd : P.det = M.det) (hu : (N : ℤ)*M.det ∣ (U : ℤ))
    (he : ∀ i j, (M i j : ZMod U) = (P i j : ZMod U)) :
    ∃ Q : ZMat d, Q*M = P ∧ Q.det = 1 ∧ (Int.castRingHom (ZMod N)).mapMatrix Q = 1 := by
  have h (i j) := dvd_trans hu ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ U).mp (he i j))
  choose k hk using h
  let K : ZMat d := Matrix.of k
  let Q : ZMat d := 1 + (N : ℤ) • (K*M.adjugate)
  have hq : Q*M = P := by
    unfold Q
    rw [add_mul,one_mul,smul_mul_assoc,mul_assoc,adjugate_mul,Matrix.mul_smul,mul_one]
    ext i j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    have hi : P i j - M i j = (N : ℤ) * M.det * K i j := hk i j
    linarith
  refine ⟨Q,hq,?_,?_⟩
  · apply mul_right_cancel₀ hm
    rw [← det_mul,hq,hd,one_mul]
  ext i j
  change (Q i j : ZMod N) = _
  simp only [Q,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases hi : i = j <;> simp [Matrix.one_apply,hi]

end SharpDistanceProfilesRationalPointsSpheres
