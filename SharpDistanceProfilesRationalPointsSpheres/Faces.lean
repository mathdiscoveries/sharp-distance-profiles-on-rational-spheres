/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.AffineNull
public import SharpDistanceProfilesRationalPointsSpheres.Attainment

/-!
# Boundary and finite atoms of the quotient variable

Any allowed ray in the limiting region is almost surely strict on its
three faces. Attainment rules out atoms at every finite level.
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

theorem faces_strict (hd : 1 ≤ d) (μ : Measure (Quotient (cosetRel d N))) [IsProbabilityMeasure μ]
    (hi : ∀ (a : motions d) (E : Set (Quotient (cosetRel d N))),
      MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E)
    (A : Set (Ix d → ZMod N)) (α t : ℝ) :
    ∀ᵐ q ∂μ, ∀ w : primitive d, allowed A w →
      let y := rayImage q.out w
      α ≤ forward y → forward y ≤ 1 → 4 * backward y ≤ t^2 * forward y →
      α < forward y ∧ forward y < 1 ∧ 4 * backward y < t^2 * forward y := by
  let B := 1+t^2/4
  have h (r s c : ℝ) (hs : s ≠ 0) : ∀ᵐ q ∂μ, q ∉ rayEvent A
      {y | y (last d) ≤ B ∧ r*y (last d)+s*y (axis d) = c} :=
    ae_iff.mpr (by simpa using affine_null hd μ hi A (r := r) (Or.inr hs) c B)
  filter_upwards [h 1 1 (2*α) one_ne_zero,h 1 1 2 one_ne_zero,
    h (t^2-4) (t^2+4) 0 (by positivity)] with q hl hu ht
  intro w ha y h₁ h₂ h₃
  have hb : y (last d) ≤ B := (hit_bounds (ray_future q.out w) h₂ h₃).2
  refine ⟨h₁.lt_of_ne ?_,h₂.lt_of_ne ?_,h₃.lt_of_ne ?_⟩
  · intro he
    apply hl
    refine ⟨q.out,Quotient.out_eq _,w,ha,hb,?_⟩
    unfold forward at he
    change 1*y (last d)+1*y (axis d) = 2*α
    linarith
  · intro he
    apply hu
    refine ⟨q.out,Quotient.out_eq _,w,ha,hb,?_⟩
    unfold forward at he
    change 1*y (last d)+1*y (axis d) = 2
    linarith
  · intro he
    apply ht
    refine ⟨q.out,Quotient.out_eq _,w,ha,hb,?_⟩
    unfold backward forward at he
    change (t^2-4)*y (last d)+(t^2+4)*y (axis d) = 0
    linarith

theorem no_finite_atoms (hd : 1 ≤ d) (μ : Measure (Quotient (cosetRel d N))) [IsProbabilityMeasure μ]
    (hi : ∀ (a : motions d) (E : Set (Quotient (cosetRel d N))),
      MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E)
    (A : Set (Ix d → ZMod N)) (α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ {q | limitY A α q = ENNReal.ofReal t} = 0 := by
  apply measure_mono_null _ (ae_iff.mp (faces_strict hd μ hi A α t))
  intro q hq h
  change limitAt A α q.out = ENNReal.ofReal t at hq
  obtain ⟨w,ha,hp,hl,hu,he⟩ := limit_attained ht q.out hq.le
  let y := rayImage q.out w
  have hn : 0 ≤ backward y := (null_coordinates (ray_future q.out w)).2.1
  have eq : 2*Real.sqrt (backward y / forward y) = t :=
    (ENNReal.ofReal_eq_ofReal_iff (by positivity) ht).mp (he.symm.trans hq)
  have hz : 4 * backward y = t^2 * forward y := by
    rw [← eq,mul_pow,Real.sq_sqrt (div_nonneg hn hp.le)]
    change 0 < forward y at hp
    rw [mul_assoc,div_mul_cancel₀ _ hp.ne']; ring
  exact (h w ha hl hu hz.le).2.2.ne hz

end SharpDistanceProfilesRationalPointsSpheres
