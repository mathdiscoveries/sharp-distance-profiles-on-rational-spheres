/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.AxisBoost
public import SharpDistanceProfilesRationalPointsSpheres.AvoidBoundary

/-!
# Nullity of the limiting faces

Bounded affine sections in the time and north coordinates have probability
zero of containing an allowed ray. The proof chooses a transverse boost
when the section involves time and an axial boost otherwise.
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

theorem bounded_boost (hd : 1 ≤ d) (i : Fin (d+1)) :
    ∃ a : ℝ → motions d, ∀ᶠ X in 𝓝[>] (1:ℝ), ∀ y : Ix d → ℝ, future d y →
      y (last d) ≤ 2 * ((a X).val *ᵥ y) (last d) ∧
      ((a X).val *ᵥ y) (last d) =
        (X^2*(y (last d)-y i.castSucc)+(y (last d)+y i.castSucc))/(2*X) ∧
      ((a X).val *ᵥ y) (axis d) = if i = Fin.last d then
        (X^2*(y (last d)-y i.castSucc)-(y (last d)+y i.castSucc))/(2*X) else -y (axis d) := by
  choose a ha using fun X : ℝ => coordinate_boost hd i (show 0 < max 1 X from zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨a,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (1:ℝ)<2))] with X (hX : 1 < X) (hX' : X < 2)
  intro y hy
  have h := ha X y
  rw [max_eq_right hX.le] at h
  refine ⟨?_,h⟩
  rw [h.1,← mul_div_assoc,le_div_iff₀ (by linarith : 0 < 2*X)]
  have he := (abs_le.mp (future_bound hy i.castSucc)).2
  nlinarith [mul_nonneg (show 0 ≤ X^2-1 by nlinarith) (sub_nonneg.mpr he),hy.1]

theorem affine_null (hd : 1 ≤ d) (μ : Measure (Quotient (cosetRel d N))) [IsProbabilityMeasure μ]
    (hi : ∀ (a : motions d) (E : Set (Quotient (cosetRel d N))),
      MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E)
    (A : Set (Ix d → ZMod N)) {r s : ℝ} (hrs : r ≠ 0 ∨ s ≠ 0) (c B : ℝ) :
    μ (rayEvent A {y | y (last d) ≤ B ∧ r*y (last d)+s*y (axis d) = c}) = 0 := by
  let i : Fin (d+1) := if r = 0 then Fin.last d else 0
  obtain ⟨a,ha⟩ := bounded_boost hd i
  refine translated_null μ hi (by
    exact (measurableSet_le (measurable_pi_apply _) measurable_const).inter
      (measurableSet_eq_fun (by fun_prop) measurable_const)) A a (2*B) ?_ ?_
  · filter_upwards [ha] with X h
    exact fun y hy he => (h y hy).1.trans (mul_le_mul_of_nonneg_left he.1 (by norm_num))
  intro y hy
  by_cases hr : r = 0
  · have hs := hrs.resolve_left (not_not.mpr hr)
    have e := time_avoid (k := -y (axis d)) (z := -y (last d))
      (Or.inr (neg_ne_zero.mpr hy.1.ne')) (c/s)
    filter_upwards [ha,e] with X h he
    intro hm
    have hc := hm.2
    rw [hr,zero_mul,zero_add,(h y hy).2.2,ite_eq_left (show i = Fin.last d by simp [i,hr])] at hc
    apply he
    rw [eq_div_iff hs]
    simp only [i,ite_eq_left hr] at hc
    rw [← hc]
    ring
  · have hj : i ≠ Fin.last d := by
      simp only [i,ite_eq_right hr]
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    have e := time_avoid (k := y (last d)) (z := y i.castSucc) (Or.inl hy.1.ne')
      ((c+s*y (axis d))/r)
    filter_upwards [ha,e] with X h he
    intro hm
    have hc := hm.2
    rw [(h y hy).2.2,ite_eq_right hj,(h y hy).2.1] at hc
    apply he
    rw [eq_div_iff hr]
    linarith

end SharpDistanceProfilesRationalPointsSpheres
