/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Boxes

/-!
# Bounded integral frames

Use the lower bound on the largest coordinate of every nonzero vector
to separate the diagonal entries of the frame from all off-diagonal
entries. Invertibility over the reals suffices here.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open Matrix

theorem bounded_frame (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ g : Matrix (Fin n) (Fin n) ℝ, |g.det| = 1 →
      (∀ z : Fin n → ℤ, z ≠ 0 → ∃ i, a ≤ |(g.mulVec (fun k => (z k : ℝ))) i|) →
      ∃ M : Matrix (Fin n) (Fin n) ℤ, M.det ≠ 0 ∧
        ∀ i j, |(g * (Int.castRingHom ℝ).mapMatrix M) i j| ≤ B := by
  let ε := a / (n+1 : ℝ)
  have hε : 0 < ε := by unfold ε; positivity
  have he : (n+1 : ℝ) * ε = a := mul_div_cancel₀ _ (by positivity)
  have hle : ε ≤ a := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨B,hB,h⟩ := axis_vectors hε n
  refine ⟨B,hB,?_⟩
  intro g hg hs
  choose z hz hb ho using h g hg
  let M := Matrix.of fun i j => z j i
  let W := g * (Int.castRingHom ℝ).mapMatrix M
  have hw (i j : Fin n) : W i j = (g.mulVec (fun k => (z j k : ℝ))) i := rfl
  have hd (j : Fin n) : a ≤ |W j j| := by
    obtain ⟨i,hi⟩ := hs (z j) (hz j)
    by_cases hij : i = j
    · subst i; exact hi
    · exact False.elim ((ho j i hij).not_ge (hle.trans hi))
  have hdet : W.det ≠ 0 := by
    apply det_ne_zero_of_sum_col_lt_diag
    intro j
    simp only [Real.norm_eq_abs]
    calc
      _ ≤ ∑ _i ∈ Finset.univ.erase j, ε := Finset.sum_le_sum fun i hi =>
        (ho j i (Finset.mem_erase.mp hi).1).le
      _ ≤ ∑ _i : Fin n, ε := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _) (fun _ _ _ => hε.le)
      _ < a := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        linarith
      _ ≤ _ := hd j
  refine ⟨M,?_,fun i j => hb j i⟩
  intro hM
  apply hdet
  unfold W
  rw [Matrix.det_mul,← RingHom.map_det,hM,map_zero,mul_zero]

end SharpDistanceProfilesRationalPointsSpheres
