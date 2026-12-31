/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.MotionGroup

/-!
# Local charts on the congruence quotient

A nonidentity integral matrix differs from the identity by at least
one in some entry. This gives neighborhoods on which projection is injective.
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

theorem gamma_countable (d N : ℕ) : {b : G d | b.val ∈ gamma d N}.Countable := by
  let f := (RingHom.mapMatrix (Int.castRingHom ℝ) : ZMat d →+* Mat d)
  have : Countable (ZMat d) := inferInstanceAs (Countable (Ix d → Ix d → ℤ))
  apply ((countable_range f).preimage (Subtype.val_injective (p := fun x => x ∈ motions d))).mono
  intro b hb
  obtain ⟨m,hm,_⟩ := integral_motion (show b.val ∈ gamma d N from hb)
  exact ⟨m,hm⟩

theorem quotient_equal {x y : G d} :
    (π₀ d N) x = (π₀ d N) y ↔ (x⁻¹*y).val ∈ gamma d N := by
  constructor
  · intro h
    obtain ⟨b,hb,hxy⟩ := coset_factor h
    have he : x * (⟨b,hb.1⟩ : G d) = y := Subtype.ext hxy
    rwa [← he,inv_mul_cancel_left]
  · intro hb
    have h : (π₀ d N) (x * (x⁻¹*y)) = (π₀ d N) x := coset_mul hb x
    rwa [mul_inv_cancel_left,eq_comm] at h

theorem local_coset (d N : ℕ) (g : G d) :
    ∃ U : Set (G d), IsOpen U ∧ g ∈ U ∧ InjOn (π₀ d N) U := by
  have h : ∀ᶠ b : G d in 𝓝 1, b.val ∈ gamma d N → b = 1 := by
    have hc : ∀ᶠ b : G d in 𝓝 1,
        ∀ i j, |b.val i j - (1 : Mat d) i j| < 1 := by
      simp only [eventually_all]
      intro i j
      apply (isOpen_lt (f := fun b : G d => |b.val i j - (1 : Mat d) i j|)
        ((continuous_subtype_val.matrix_elem i j).sub continuous_const).abs continuous_const).mem_nhds
      change |(1 : Mat d) i j - (1 : Mat d) i j| < 1
      simp
    filter_upwards [hc] with b he hb
    apply Subtype.ext
    ext i j
    obtain ⟨z,hz,_⟩ := hb.2 i j
    have hi := abs_lt.mp (he i j)
    change b.val i j = (1 : Mat d) i j
    rw [hz,Matrix.one_apply] at hi ⊢
    split at * <;> norm_cast at * <;> omega
  have hf : Continuous (fun p : G d × G d => p.1⁻¹ * p.2) := by fun_prop
  have ht := hf.tendsto (g,g)
  simp only [inv_mul_cancel] at ht
  have hp := ht.eventually h
  rw [nhds_prod_eq] at hp
  obtain ⟨s,hs,t,ht',he⟩ := eventually_prod_iff.mp hp
  refine ⟨interior {x | s x} ∩ interior {x | t x},isOpen_interior.inter isOpen_interior,
    ⟨mem_interior_iff_mem_nhds.mpr hs,mem_interior_iff_mem_nhds.mpr ht'⟩,?_⟩
  intro x hx y hy heq
  exact (inv_mul_eq_one.mp (@he x (interior_subset hx.1) y (interior_subset hy.2)
    (quotient_equal.mp heq)))
end SharpDistanceProfilesRationalPointsSpheres
