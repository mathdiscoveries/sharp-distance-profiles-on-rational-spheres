/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Parabolic
public import SharpDistanceProfilesRationalPointsSpheres.Tangent

/-!
# Integral translations preserving permission

The translation parameter is twice the level. Recover divisibility
of the initial vector from divisibility of the translated vector by
pairing first with the marked vector, then with the tangent vector.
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

theorem translate_allowed {v w : primitive d} {t : Ix d → ℤ} {n : ℕ}
    (hw : allowed A w) (hn : 0 < n) (he : pairing w v = n)
    (ht : lorentz d (realV t) (realV v.val) = 0) :
    ∃ u : primitive d, allowed A u ∧
      lorentz d (realV u.val) (realV v.val) = n ∧
      ∃ c : ℝ, realV u.val = realV w.val + (2*(N : ℝ)*n) • realV t - c • realV v.val := by
  obtain ⟨s,hs⟩ := integral_form w.val t
  obtain ⟨r,hr⟩ := integral_form t t
  let a : ℤ := 2*N*n
  let c : ℤ := 2*N*s + 2*(N : ℤ)^2*n*r
  let z : Ix d → ℤ := w.val + a • t - c • v.val
  have hz : realV z = realV w.val + (a : ℝ) • realV t - (c : ℝ) • realV v.val := by
    funext i
    simp only [z,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sub,
      Int.cast_add,Int.cast_mul]
  have hp : lorentz d (realV w.val) (realV v.val) = n := by
    rw [pairing_cast,he,Int.cast_natCast]
  have ha : (a : ℝ) = 2*(N : ℝ)*n := by simp [a]
  have h := translation_form ((future_cast v.val).mpr ⟨v.property.1,v.property.2.1⟩)
    ((future_cast w.val).mpr ⟨w.property.1,w.property.2.1⟩)
    (by exact_mod_cast hn : (0 : ℝ) < n) hp ht ha
    (c := (c : ℝ)) (by rw [hs,hr]; simp [c])
  have h₁ : lorentz d (realV z) (realV v.val) = n := by rw [hz]; exact h.1
  have h₂ : lorentz d (realV z) (realV t) = ((s+a*r : ℤ) : ℝ) := by
    rw [hz,h.2.1,hs,hr]
    push_cast
    rfl
  have h₃ : future d (realV z) := by rw [hz]; exact h.2.2
  have hf := (future_cast z).mp h₃
  have prim : z ∈ primitive d := by
    refine ⟨hf.1,hf.2,?_⟩
    intro p hdiv
    have dn : (p : ℤ) ∣ n := cast_divisor hdiv (by rw [Int.cast_natCast]; exact h₁ :
      lorentz d (realV z) (realV v.val) = ((n : ℤ) : ℝ))
    have da : (p : ℤ) ∣ a := dvd_mul_of_dvd_right dn _
    have ds : (p : ℤ) ∣ s := (dvd_add_left (dvd_mul_of_dvd_left da r)).mp
      (cast_divisor hdiv h₂)
    have dc : (p : ℤ) ∣ c := dvd_add (dvd_mul_of_dvd_right ds _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dn _) _)
    apply w.property.2.2
    intro i
    have hd : (p : ℤ) ∣ w.val i + a*t i - c*v.val i := hdiv i
    exact (dvd_add_left (dvd_mul_of_dvd_left da _)).mp
      ((dvd_sub_left (dvd_mul_of_dvd_left dc _)).mp hd)
  refine ⟨⟨z,prim⟩,?_,h₁,(c : ℝ),?_⟩
  · have eq : (fun i => (z i : ZMod N)) = (fun i => (w.val i : ZMod N)) := by
      funext i
      change ((w.val i + a*t i - c*v.val i : ℤ) : ZMod N) = _
      simp [a,c]
    change (fun i => (z i : ZMod N)) ∈ A
    rw [eq]
    exact hw
  · rw [← ha]
    exact hz

end SharpDistanceProfilesRationalPointsSpheres
