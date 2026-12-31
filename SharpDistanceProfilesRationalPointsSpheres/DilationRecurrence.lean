/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Rescale

/-!
# A dilation recurrence for the finite part of an asymptotic

Iterating a contracting recurrence gives a geometric error bound.
The growth assumption removes the homogeneous solution along each
geometric sequence of heights.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology

theorem dilation_recurrence {f : ℝ → ℝ} {r C : ℝ} (hr : r ∈ Ioo (0:ℝ) 1)
    (h : Tendsto (fun T => f T - r * f (4*T)) atTop (𝓝 C))
    (hg : ∀ T : ℝ, 0 < T → Tendsto (fun n : ℕ => r^n * f (4^n*T)) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 (C/(1-r))) := by
  let K := C/(1-r)
  have hk : K - r*K = C := by
    have := sub_pos.mpr hr.2
    unfold K
    field_simp
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h0 := hr.1
  have h1 := sub_pos.mpr hr.2
  obtain ⟨X,hX⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.mp h (ε/2*(1-r)) (by positivity))
  have hstep (n : ℕ) (T : ℝ) (hT : 0 < T) (ht : X ≤ T) :
      |f T - K| ≤ ε/2 + r^n * |f (4^n*T) - K| := by
    induction n generalizing T with
    | zero => simp; linarith
    | succ n ih =>
      have hx := hX T ht
      rw [Real.dist_eq] at hx
      have hy := mul_le_mul_of_nonneg_left (ih (4*T) (by positivity) (by linarith)) h0.le
      rw [← abs_of_pos h0,← abs_mul] at hy
      simp only [abs_of_pos h0] at hy
      rw [pow_succ,pow_succ,show 4^n*4*T = (4:ℝ)^n*(4*T) by ring]
      rw [abs_lt] at hx
      rw [abs_le]
      have hz := abs_le.mp hy
      constructor <;> linarith
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop X] with T hT ht
  have hz := (hg T hT).sub ((tendsto_pow_atTop_nhds_zero_of_lt_one h0.le hr.2).mul_const K)
  simp only [zero_mul,sub_zero,← mul_sub] at hz
  have hu := (hz.abs.const_add (ε/2))
  rw [abs_zero,add_zero] at hu
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (ge_of_tendsto hu ?_) (by linarith)
  refine Eventually.of_forall fun n => ?_
  rw [abs_mul,abs_of_pos (pow_pos h0 _)]
  exact hstep n T hT ht

end SharpDistanceProfilesRationalPointsSpheres
