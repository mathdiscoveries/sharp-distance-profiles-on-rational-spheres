/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Hopf
public import Mathlib.NumberTheory.SumTwoSquares

/-!
# Finite Gaussian norm shells

These shells group the reciprocal norm series by its denominator.
Multiplication by a nonzero Gaussian integer a identifies the shell
of norm k with the elements divisible by a in the shell of norm N(a)k.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology
local notation "GZ" => GaussianInt


theorem shell_finite (n : ℕ) : {z : GZ | z.norm = n}.Finite := by
  let R := Icc (-(n:ℤ)) (n:ℤ)
  apply (show ((R ×ˢ R) : Set (ℤ × ℤ)).Finite from
    (finite_Icc _ _).prod (finite_Icc _ _)).of_injOn (f := fun z : GZ => (z.re,z.im))
  · intro z hz
    change z.norm = n at hz
    simp [Zsqrtd.norm_def] at hz
    change (- (n:ℤ) ≤ z.re ∧ z.re ≤ n) ∧ - (n:ℤ) ≤ z.im ∧ z.im ≤ n
    constructor <;> constructor <;> nlinarith [sq_nonneg z.im, sq_nonneg z.re]
  · intro z _ w _ h
    exact Zsqrtd.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- All Gaussian integers of norm exactly n, with signs and order retained. -/
def normShell (n : ℕ) : Finset GZ := (shell_finite n).toFinset

@[simp] theorem mem_normShell {z : GZ} {n : ℕ} : z ∈ normShell n ↔ z.norm = n :=
  (shell_finite n).mem_toFinset

theorem first_shell : (normShell 1).card = 4 := by
  have h : normShell 1 = {⟨1,0⟩,⟨-1,0⟩,⟨0,1⟩,⟨0,-1⟩} := by
    ext z
    simp [Zsqrtd.ext_iff,Zsqrtd.norm_def]
    constructor
    · intro hz
      have ha : -1 ≤ z.re ∧ z.re ≤ 1 := by constructor <;> nlinarith [sq_nonneg z.im]
      have hb : -1 ≤ z.im ∧ z.im ≤ 1 := by constructor <;> nlinarith [sq_nonneg z.re]
      obtain ⟨a,b⟩ := ha
      obtain ⟨c,d⟩ := hb
      interval_cases z.re <;> interval_cases z.im <;> simp_all
    rintro (⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩) <;> simp [h,k]
  rw [h]
  decide

theorem shell_image {p : ℕ} {a : GZ} (hp : 0 < p) (ha : a.norm = p) (k : ℕ) (z : GZ) :
    z ∈ (normShell k).image (a * ·) ↔ z ∈ normShell (p*k) ∧ a ∣ z := by
  simp only [Finset.mem_image,mem_normShell,Nat.cast_mul]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨by rw [Zsqrtd.norm_mul,ha,hw],dvd_mul_right _ _⟩
  rintro ⟨hz,w,rfl⟩
  rw [Zsqrtd.norm_mul,ha] at hz
  exact ⟨w,mul_left_cancel₀ (by positivity : (p:ℤ) ≠ 0) hz,rfl⟩

end SharpDistanceProfilesRationalPointsSpheres
