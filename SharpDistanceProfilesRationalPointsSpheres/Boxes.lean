/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Definitions
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Independent short vectors from thin boxes

Pull a symmetric box back through a volume preserving matrix and apply
Minkowski's theorem to the coordinate lattice. One long axis per box
suffices when the lattice has a positive lower bound on vector length.
Strict diagonal dominance then gives a frame, possibly of index above one.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open Matrix
variable {n : ℕ}

theorem box_vector (g : Matrix (Fin n) (Fin n) ℝ) (hg : |g.det| = 1)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (hp : 1 < ∏ i, w i) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ ∀ i, |(g.mulVec (fun j => (z j : ℝ))) i| < w i := by
  let b := Pi.basisFun ℝ (Fin n)
  let S := Set.pi univ fun i => Ioo (-w i) (w i)
  let f := Matrix.toLin' g
  have hd : LinearMap.det f ≠ 0 := by
    rw [show f = Matrix.toLin' g from rfl,LinearMap.det_toLin']
    exact abs_pos.mp (by rw [hg]; norm_num)
  have hvol : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun,volume_pi,Measure.pi_pi]
    simp
  have hS : volume (ZSpan.fundamentalDomain b) *
      2 ^ Module.finrank ℝ (Fin n → ℝ) < volume (f ⁻¹' S) := by
    rw [Measure.addHaar_preimage_linearMap volume hd,abs_inv,
      show LinearMap.det f = g.det from LinearMap.det_toLin' g,hg,inv_one,ENNReal.ofReal_one,
      one_mul,hvol,one_mul,Module.finrank_pi,Fintype.card_fin]
    unfold S
    rw [Real.volume_pi_Ioo]
    simp_rw [sub_neg_eq_add,← two_mul]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg (by norm_num) (hw i).le),
      Finset.prod_mul_distrib, Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    have h : (2:ℝ)^n < 2^n * ∏ i, w i := lt_mul_of_one_lt_right (by positivity) hp
    simpa using ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < (2:ℝ)^n * ∏ i, w i) |>.mpr h
  have hs : ∀ x ∈ f ⁻¹' S, -x ∈ f ⁻¹' S := by
    intro x hx
    rw [mem_preimage,map_neg]
    intro i hi
    obtain ⟨hl,hu⟩ := hx i hi
    simpa only [Pi.neg_apply,mem_Ioo,neg_lt_neg_iff,neg_lt] using
      (show -w i < -(f x i) ∧ -(f x i) < w i from ⟨neg_lt_neg hu,by linarith⟩)
  have hc : Convex ℝ (f ⁻¹' S) :=
    (convex_pi (s := univ) fun i _ => convex_Ioo (-w i) (w i)).linear_preimage f
  let L := (Submodule.span ℤ (range b)).toAddSubgroup
  have hi (x : L) (i : Fin n) : ∃ z : ℤ, (z : ℝ) = x.val i :=
    (b.mem_span_iff_repr_mem ℤ x.val).mp x.property i
  choose coord hcoord using hi
  have : Countable L := Function.Injective.countable (f := coord) (by
    intro x y h
    apply Subtype.ext
    funext i
    rw [← hcoord x i,← hcoord y i,h])
  obtain ⟨x,hx,hbox⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) hs hc hS
  let z := coord x
  have hz := hcoord x
  have he : (fun j => (z j : ℝ)) = x.val := funext hz
  refine ⟨z,?_,fun i => ?_⟩
  · intro h
    apply hx
    apply Subtype.ext
    rw [← he,h]
    funext i
    simp
  · rw [he,abs_lt]
    exact hbox i (mem_univ _)

/-- Use each long axis successively to produce a column of the frame. -/
theorem axis_vectors {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ g : Matrix (Fin n) (Fin n) ℝ, |g.det| = 1 →
      ∀ j : Fin n, ∃ z : Fin n → ℤ, z ≠ 0 ∧
        (∀ i, |(g.mulVec (fun k => (z k : ℝ))) i| ≤ B) ∧
        ∀ i, i ≠ j → |(g.mulVec (fun k => (z k : ℝ))) i| < ε := by
  let K := 1 + 2 / ε^n
  have hk : 1 < K := by unfold K; exact lt_add_of_pos_right _ (by positivity)
  have hk' : 0 < K := by linarith
  refine ⟨ε*K,mul_pos hε hk',?_⟩
  intro g hg j
  let w := fun i : Fin n => ε * (if i = j then K else 1)
  have hw : ∀ i, 0 < w i := by intro i; unfold w; split <;> positivity
  have hp : 1 < ∏ i, w i := by
    unfold w
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      Finset.prod_ite_eq' _ j,ite_eq_left (Finset.mem_univ _)]
    unfold K
    rw [mul_add,mul_div_cancel₀ _ (pow_ne_zero _ hε.ne')]
    linarith [pow_pos hε n]
  obtain ⟨z,hz,h⟩ := box_vector g hg w hw hp
  refine ⟨z,hz,fun i => (h i).le.trans ?_,fun i hij => ?_⟩
  · unfold w
    exact mul_le_mul_of_nonneg_left (by split <;> first | exact le_rfl | exact hk.le) hε.le
  · simpa [w,hij] using h i

end SharpDistanceProfilesRationalPointsSpheres
