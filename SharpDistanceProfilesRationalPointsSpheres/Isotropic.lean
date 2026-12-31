/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Gram

/-!
# Bounded primitive null vectors

A very short vector gives a primitive null ray directly. Otherwise the
bounded frame supplies a short integral isotropic combination through
the finite set of Gram matrices.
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

theorem bounded_gram_entries {g : Mat d} {M : ZMat d} {b : ℝ}
    (hg : ∀ x y, lorentz d (g *ᵥ x) (g *ᵥ y) = lorentz d x y)
    (hM : ∀ i j, |(g * realM M) i j| ≤ b) :
    ∀ i j, |lorentz d ((realM M).col i) ((realM M).col j)| ≤ (d+2 : ℝ)*(b*b) := by
  intro i j
  rw [← hg]
  exact form_bound (fun k => hM k i) (fun k => hM k j)

theorem short_ray (u : primitive d) :
    ∃ B : ℝ, 0 < B ∧ ∀ g : Mat d,
      (∀ x y, lorentz d (g *ᵥ x) (g *ᵥ y) = lorentz d x y) →
      ∃ v : primitive d, ∀ i, |(g *ᵥ realV v.val) i| ≤ B := by
  let a : ℝ := 1 / (d+3 : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have ha1 : a < 1 := (div_lt_one (by positivity : 0 < (d+3 : ℝ))).mpr (by linarith)
  have ha2 : (d+2 : ℝ)*a < 1 := by
    unfold a
    rw [← mul_div_assoc,div_lt_one (by positivity)]
    linarith
  obtain ⟨b,hb,h⟩ := bounded_frame (d+2) ha
  obtain ⟨K,_,hk⟩ := bounded_isotropic u ((d+2 : ℝ)*(b*b))
  refine ⟨max a (b*K),lt_max_of_lt_left ha,?_⟩
  intro g hg
  by_cases hs : ∀ z : Ix d → ℤ, z ≠ 0 → ∃ i, a ≤ |(g *ᵥ realV z) i|
  · obtain ⟨M,hm,hM⟩ := h g (form_det hg) hs
    obtain ⟨c,hc,hn,hk'⟩ := hk M hm (bounded_gram_entries hg hM)
    have hz : M *ᵥ c ≠ 0 := fun he =>
      hc (mulVec_injective_of_det_ne_zero hm (he.trans (mulVec_zero M).symm))
    have he : realV (M *ᵥ c) = realM M *ᵥ realV c :=
      funext fun k => (Int.castRingHom ℝ).map_mulVec M c k
    rw [← he] at hn
    refine extract_primitive hz hn ?_
    intro i
    change |(g *ᵥ realV (M *ᵥ c)) i| ≤ _
    rw [he,mulVec_mulVec]
    apply le_trans _ (le_max_right _ _)
    change |∑ k, (g * realM M) i k * (c k : ℝ)| ≤ b * K
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left hk' hb.le)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hM i k) (abs_nonneg _)
  · obtain ⟨v,hv⟩ := small_primitive hg ha2 ha1 hs
    exact ⟨v,fun i => (hv i).trans (le_max_left _ _)⟩

end SharpDistanceProfilesRationalPointsSpheres
