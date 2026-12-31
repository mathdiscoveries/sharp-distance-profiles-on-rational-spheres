/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Isotropic
public import SharpDistanceProfilesRationalPointsSpheres.Boost
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Finite data for marked frames

Normalize each marked primitive ray to time one. The resulting frame
has bounded determinant, bounded integral Gram entries, and bounded
integral pairings with the marked vector.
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

theorem frame_det_bound {g : Mat d} {M : ZMat d} {B : ℝ}
    (hg : |g.det| = 1) (hb : ∀ i j, |(g * realM M) i j| ≤ B) :
    M.det.natAbs ≤ ⌈Nat.factorial (d+2) • B ^ (d+2)⌉₊ := by
  have h := Matrix.det_le (A := g * realM M) (x := B)
    (abv := AbsoluteValue.abs) hb
  change |(g * realM M).det| ≤ _ at h
  rw [det_mul,abs_mul,hg,one_mul,← (Int.castRingHom ℝ).map_det,Fintype.card_fin] at h
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_natAbs,Int.cast_abs]
  exact h.trans (Nat.le_ceil _)

theorem marked_data (d : ℕ) :
    ∃ (M : primitive d → ZMat d) (m : ℕ),
      (∀ v, (M v).det ≠ 0 ∧ (M v).det.natAbs ≤ m) ∧
      (range fun v => fun ij : Ix d × Ix d =>
        lorentz d ((realM (M v)).col ij.1) ((realM (M v)).col ij.2)).Finite ∧
      (range fun v => fun i => lorentz d ((realM (M v)).col i) (fun k => (v.val k : ℝ))).Finite := by
  obtain ⟨B,_,hb⟩ := marked_frame d
  choose g hg hg' using fun v : primitive d => normalized_ray v
  choose M hm hM using fun v => hb v (g v) (hg v) (hg' v)
  refine ⟨M,_,fun v => ⟨hm v,frame_det_bound (form_det (hg v)) (hM v)⟩,
    finite_grams M (fun v => bounded_gram_entries (hg v) (hM v)),?_⟩
  refine finite_integral_range (C := (d+2 : ℝ)*(B*1)) ?_ ?_
  · intro v i
    rw [← hg v]
    exact form_bound (fun k => hM v k i) (unit_height_bound (hg v) (hg' v))
  · exact fun v i => integral_form ((M v).col i) v.val

theorem finite_joint {X Y Z : Type} {f : X → Y} {g : X → Z}
    (hf : (range f).Finite) (hg : (range g).Finite) :
    (range fun x => (f x,g x)).Finite := by
  have : Finite (range f) := hf.to_subtype
  have : Finite (range g) := hg.to_subtype
  refine (finite_range (fun p : range f × range g => (p.1.val,p.2.val))).subset ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨(⟨_,mem_range_self x⟩,⟨_,mem_range_self x⟩),rfl⟩

theorem finite_partition {X Y Z : Type} (f : X → Y) (g : X → Z)
    (hf : (range f).Finite) (he : ∀ x y, f x = f y → g x = g y) :
    (range g).Finite := by
  have : Finite (range f) := hf.to_subtype
  refine (finite_range (fun i : range f => g i.property.choose)).subset ?_
  rintro _ ⟨x,rfl⟩
  let i : range f := ⟨_,mem_range_self x⟩
  exact ⟨i,he _ _ i.property.choose_spec⟩

end SharpDistanceProfilesRationalPointsSpheres
