/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.CountMean

/-!
# Maximum principle for dilation averages

A strict gap below the supremum at large heights propagates down
by a fixed factor at each step.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology

theorem dilation_max {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {r : Ω → ℝ} (hr : ∀ a, 0 < r a)
    (he : ∃ E, MeasurableSet E ∧ 0 < ν.real E ∧ ∀ a ∈ E, r a ≤ 3/4)
    {F : ℝ → ℝ} (h0 : Tendsto F (𝓝 0) (𝓝 0)) (ht : ∀ᶠ t in atTop, F t ≤ 0)
    (hb : ∀ R, ∃ B, ∀ t, 0 < t → t ≤ R → F t ≤ B)
    (hi : ∀ t, 0 < t → Integrable (fun a => F (t/r a)) ν)
    (ha : ∀ t, 0 < t → F t ≤ ∫ a, F (t/r a) ∂ν) :
    ∀ t, 0 < t → F t ≤ 0 := by
  obtain ⟨E,hE,hp,he⟩ := he
  obtain ⟨R,hR⟩ := eventually_atTop.1 ht
  obtain ⟨B,hB⟩ := hb R
  let S := F '' Ioi (0:ℝ)
  let M := sSup S
  have hS : S.Nonempty := ⟨_,1,one_pos,rfl⟩
  have hu : BddAbove S := by
    refine ⟨max B 0,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact (le_total t R).elim (fun h => le_max_of_le_left (hB t ht h))
      fun h => le_max_of_le_right (hR t h)
  have hm (t) (ht : 0 < t) : F t ≤ M := le_csSup hu ⟨_,ht,rfl⟩
  intro t ht
  by_contra! hx
  have hp' := hx.trans_le (hm t ht)
  have gap (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → R * (3/4:ℝ)^n ≤ t → F t ≤ M - δ := by
    induction n with
    | zero =>
      refine ⟨M,hp',fun t _ h => ?_⟩
      simpa using hR t (by simpa using h)
    | succ n ih =>
      obtain ⟨δ,hδ,hh⟩ := ih
      refine ⟨ν.real E * δ,by positivity,fun t ht h => ?_⟩
      have hi' : Integrable (E.indicator fun _ => δ) ν := (integrable_const _).indicator hE
      calc
        F t ≤ _ := ha t ht
        _ ≤ ∫ a, M - E.indicator (fun _ => δ) a ∂ν := by
          refine integral_mono (hi t ht) ((integrable_const _).sub hi') fun a => ?_
          have hq := div_pos ht (hr a)
          by_cases e : a ∈ E
          · rw [indicator_of_mem e]
            apply hh _ hq
            rw [le_div_iff₀ (hr a)]
            rcases le_total (R*(3/4:ℝ)^n) 0 with hl|hl
            · exact (mul_nonpos_of_nonpos_of_nonneg hl (hr a).le).trans ht.le
            rw [pow_succ,← mul_assoc] at h
            exact (mul_le_mul_of_nonneg_left (he _ e) hl).trans h
          rw [indicator_of_notMem e,sub_zero]
          exact hm _ hq
        _ = _ := by
          rw [integral_sub (integrable_const M) hi',integral_indicator hE,setIntegral_const]
          simp
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num)).const_mul R
  rw [mul_zero] at hl
  obtain ⟨ε,hε,hs⟩ := Metric.eventually_nhds_iff.mp
    (h0.eventually (gt_mem_nhds (half_pos hp')))
  obtain ⟨k,hk⟩ := (hl.eventually (gt_mem_nhds hε)).exists
  obtain ⟨δ',hδ',hh'⟩ := gap k
  suffices M ≤ max (M/2) (M-δ') by linarith [max_lt (half_lt_self hp') (sub_lt_self M hδ')]
  apply csSup_le hS
  rintro _ ⟨u,hu,rfl⟩
  change 0 < u at hu
  rcases le_total (R*(3/4:ℝ)^k) u with h|h
  · exact le_max_of_le_right (hh' _ hu h)
  exact le_max_of_le_left (le_of_lt (hs (by rw [Real.dist_eq,sub_zero,abs_of_pos hu]; exact h.trans_lt hk)))

end SharpDistanceProfilesRationalPointsSpheres
