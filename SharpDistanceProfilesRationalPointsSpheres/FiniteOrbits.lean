/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.FrameData
public import SharpDistanceProfilesRationalPointsSpheres.MatchFrames

/-!
# Finiteness of congruence orbits

A common modulus divisible by the level times every frame determinant
makes the frame residues one more finite invariant. Equal data yield
equal orbits, without imposing a height bound on the marked vectors.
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

/-- The orbit finiteness assertion for the principal congruence subgroup. -/
theorem finite_orbits (d : ℕ) (hN : 1 ≤ N) : (range (orbit (d := d) N)).Finite := by
  obtain ⟨M,m,hm,hg,hv⟩ := marked_data d
  let U := N * Nat.factorial m
  have hu : 0 < U := Nat.mul_pos hN (Nat.factorial_pos _)
  have : NeZero U := ⟨hu.ne'⟩
  have hd : (range fun v => (M v).det).Finite := by
    refine (finite_Icc (-(m : ℤ)) m).subset ?_
    rintro _ ⟨v,rfl⟩
    apply abs_le.mp
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (hm v).2
  have hr : (range fun v => fun i j => (M v i j : ZMod U)).Finite :=
    finite_univ.subset (subset_univ _)
  have hf := finite_joint hd (finite_joint hr (finite_joint hg hv))
  refine finite_partition _ _ hf ?_
  intro v w he
  obtain ⟨he,hc⟩ := Prod.mk.inj he
  obtain ⟨hr',hf'⟩ := Prod.mk.inj hc
  obtain ⟨hg',hv'⟩ := Prod.mk.inj hf'
  have hdiv : (N : ℤ)*(M v).det ∣ (U : ℤ) := by
    unfold U
    rw [Nat.cast_mul]
    exact mul_dvd_mul_left _ (Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr
      (Nat.dvd_factorial (Int.natAbs_pos.mpr (hm v).1) (hm v).2)))
  exact matched_orbit (hm v).1 he.symm hdiv
    (fun i j => congrFun (congrFun hr' i) j)
    (fun i j => congrFun hg' (i,j)) (fun i => congrFun hv' i)

end SharpDistanceProfilesRationalPointsSpheres
