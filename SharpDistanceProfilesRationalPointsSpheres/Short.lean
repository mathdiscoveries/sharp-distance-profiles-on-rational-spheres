/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Primitive
public import SharpDistanceProfilesRationalPointsSpheres.Frame

/-!
# A lower bound away from short null vectors

Two vectors with bounded coordinates have bounded Lorentz pairing.
Integrality forces a sufficiently short vector to be null. When a
primitive ray has been moved to height one, that vector must lie on
the marked ray and cannot be shorter than the marked vector.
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

theorem form_bound {x y : Ix d → ℝ} {B C : ℝ}
    (hx : ∀ i, |x i| ≤ B) (hy : ∀ i, |y i| ≤ C) :
    |lorentz d x y| ≤ (d+2 : ℝ) * (B*C) := by
  have h (i) : |x i*y i| ≤ B*C := by
    rw [abs_mul]
    exact mul_le_mul (hx i) (hy i) (abs_nonneg _) ((abs_nonneg _).trans (hx i))
  unfold lorentz
  refine (abs_sub _ _).trans (le_trans (add_le_add (h _) (Finset.abs_sum_le_sum_abs _ _)) ?_)
  refine (add_le_add le_rfl (Finset.sum_le_sum
    (s := Finset.univ) (fun i _ => h (Fin.castSucc (n := d+1) i)))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact le_of_eq (by ring)

theorem integral_form (x y : Ix d → ℤ) : ∃ z : ℤ,
    lorentz d (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) = z := by
  refine ⟨x (last d)*y (last d) - ∑ i : Fin (d+1), x i.castSucc * y i.castSucc,?_⟩
  unfold lorentz
  push_cast
  rfl

theorem small_form {g : Mat d}
    (hg : ∀ x y, lorentz d (g *ᵥ x) (g *ᵥ y) = lorentz d x y)
    {x y : Ix d → ℤ} {a : ℝ} (ha : (d+2 : ℝ)*a < 1)
    (hx : ∀ i, |(g *ᵥ fun k => (x k : ℝ)) i| ≤ a)
    (hy : ∀ i, |(g *ᵥ fun k => (y k : ℝ)) i| ≤ 1) :
    lorentz d (fun k => (x k : ℝ)) (fun k => (y k : ℝ)) = 0 := by
  have h := form_bound hx hy
  obtain ⟨z,hz⟩ := integral_form x y
  rw [hg,hz,mul_one] at h
  rw [hz]
  exact_mod_cast Int.abs_lt_one_iff.mp (show |z| < 1 by exact_mod_cast h.trans_lt ha)

theorem small_primitive {g : Mat d} {a : ℝ}
    (hg : ∀ x y, lorentz d (g *ᵥ x) (g *ᵥ y) = lorentz d x y)
    (ha : (d+2 : ℝ)*a < 1) (ha1 : a < 1)
    (hs : ¬ ∀ z : Ix d → ℤ, z ≠ 0 → ∃ i, a ≤ |(g *ᵥ fun k => (z k : ℝ)) i|) :
    ∃ v : primitive d, ∀ i, |(g *ᵥ fun k => (v.val k : ℝ)) i| ≤ a := by
  push Not at hs
  obtain ⟨z,hz,h⟩ := hs
  exact extract_primitive hz (small_form hg ha (fun i => (h i).le)
    (fun i => (h i).le.trans ha1.le)) (fun i => (h i).le)

theorem unit_height_bound {g : Mat d} {v : primitive d}
    (hg : ∀ x y, lorentz d (g *ᵥ x) (g *ᵥ y) = lorentz d x y)
    (hv : (g *ᵥ fun k => (v.val k : ℝ)) (last d) = 1) :
    ∀ i, |(g *ᵥ fun k => (v.val k : ℝ)) i| ≤ 1 := by
  let y := g *ᵥ fun k => (v.val k : ℝ)
  have hn : lorentz d y y = 0 := (hg _ _).trans
    (((future_cast v.val).mpr ⟨v.property.1,v.property.2.1⟩).2)
  change y (last d) = 1 at hv
  have h : ∑ i : Fin (d+1), y i.castSucc ^ 2 = 1 := by
    unfold lorentz at hn
    rw [hv,one_mul] at hn
    simpa only [sq] using (sub_eq_zero.mp hn).symm
  intro i
  change |y i| ≤ 1
  refine Fin.lastCases (by rw [hv,abs_one]) (fun j => ?_) i
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs,one_pow]
  exact (Finset.single_le_sum (f := fun k : Fin (d+1) => y k.castSucc ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans h.le

theorem marked_frame (d : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ v : primitive d, ∀ g : Mat d,
      (∀ x y, lorentz d (g *ᵥ x) (g *ᵥ y) = lorentz d x y) →
      (g *ᵥ fun k => (v.val k : ℝ)) (last d) = 1 →
      ∃ M : ZMat d, M.det ≠ 0 ∧ ∀ i j, |(g * (Int.castRingHom ℝ).mapMatrix M) i j| ≤ B := by
  let a : ℝ := 1 / (d+3 : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have ha1 : a < 1 := (div_lt_one (by positivity : 0 < (d+3 : ℝ))).mpr (by linarith)
  have ha2 : (d+2 : ℝ)*a < 1 := by
    unfold a
    rw [← mul_div_assoc,div_lt_one (by positivity)]
    linarith
  obtain ⟨B,hB,h⟩ := bounded_frame (d+2) ha
  refine ⟨B,hB,?_⟩
  intro v g hg hv
  apply h g (form_det hg)
  by_contra hs
  obtain ⟨w,hw⟩ := small_primitive hg ha2 ha1 hs
  have hp := small_form hg ha2 hw (unit_height_bound hg hv)
  rw [pairing_cast,Int.cast_eq_zero] at hp
  have he : w = v := Classical.byContradiction fun hn => (positive_pairing hn).ne' hp
  subst w
  have h' := hw (last d)
  rw [hv,abs_one] at h'
  exact ha1.not_ge h'

end SharpDistanceProfilesRationalPointsSpheres
