/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.WeightedSections

/-!
# Counting through a possibly open endpoint

Closed height sections control every initial segment with the same endpoint.
Taking the lower estimate from the left allows an arbitrary subset at that
endpoint. The two bounds serve respectively for domination and convergence.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology
variable {i : Set (primitive d)} {Y : ℝ}

theorem height_count (s : Set (primitive d)) (hY : 0 ≤ Y)
    (hs : ∀ v ∈ s, height v ≤ Y) :
    (s.ncard : ℝ) ≤ 5^(d+1) * Y^d := by
  have hf := (finite_section Y).subset (show s ⊆ _ from fun v hv => hs v hv)

  have hh : ∀ v ∈ hf.toFinset, Real.sqrt (height v) ≤ Real.sqrt Y :=
    fun v hv => Real.sqrt_le_sqrt (hs v (hf.mem_toFinset.mp hv))
  by_cases hy : 1 ≤ Y
  · have h := root_count hf.toFinset (Real.one_le_sqrt.mpr hy) hh
    rw [← pow_mul,mul_comm d 2,pow_mul,Real.sq_sqrt hY] at h
    rwa [← ncard_eq_toFinset_card s hf] at h
  have he : s = ∅ := eq_empty_of_forall_notMem fun v hv => hy ((ht_one v).trans (hs v hv))
  subst s
  simp
  positivity

theorem count_control (hc : Tendsto (scaledCount i) atTop (𝓝 (density i)))
    {η : ℝ} (hη : 0 < η) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ Y : ℝ, 0 ≤ Y →
      |({v ∈ i | height v ≤ Y}.ncard : ℝ) - density i * Y^d| ≤ η * Y^d + H := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((hc.eventually
    (Metric.ball_mem_nhds _ hη)).and (eventually_gt_atTop (0:ℝ)))
  have hm := (hM M le_rfl).2
  refine ⟨(5^(d+1) + |density i|) * M^d,by positivity,?_⟩
  intro Y hY
  rcases le_total Y M with h|h
  · apply le_add_of_nonneg_of_le (by positivity)
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _),abs_mul,abs_of_nonneg (pow_nonneg hY _)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY h d)
      (by positivity : (0:ℝ) ≤ 5^(d+1) + |density i|))
    rw [add_mul]
    exact add_le_add_left (height_count _ hY fun _ hv => hv.2) _
  have hh := (hM Y h).1
  have hy := hm.trans_le h
  rw [Real.dist_eq,scaledCount,div_sub' (by positivity),mul_comm (Y^d) (density i),abs_div,
    abs_of_nonneg (pow_nonneg hY _),div_lt_iff₀ (by positivity)] at hh
  exact hh.le.trans (le_add_of_nonneg_right (by positivity))

theorem endpoint_control (hd : 1 ≤ d) {η H : ℝ} (hH : 0 ≤ H)
    (hc : ∀ Y : ℝ, 0 ≤ Y →
      |({v ∈ i | height v ≤ Y}.ncard : ℝ) - density i * Y^d| ≤ η * Y^d + H)
    (hY : 0 ≤ Y) (s : Set (primitive d))
    (hl : {v ∈ i | height v < Y} ⊆ s) (hu : s ⊆ {v ∈ i | height v ≤ Y}) :
    |(s.ncard : ℝ) - density i * Y^d| ≤ η * Y^d + H := by
  have hf : {v ∈ i | height v ≤ Y}.Finite :=
    (finite_section Y).subset (fun _ h => h.2)
  apply abs_sub_le_iff.mpr
  refine ⟨(sub_le_sub (Nat.cast_le.mpr (ncard_le_ncard hu hf)) le_rfl).trans (abs_le.mp (hc Y hY)).2,?_⟩
  rcases hY.eq_or_lt with he | he
  · subst Y
    rw [zero_pow (by omega : d ≠ 0),mul_zero,mul_zero,zero_add]
    exact (sub_nonpos.mpr (Nat.cast_nonneg _)).trans hH
  have ht : Tendsto (fun x : ℝ => density i * x^d - s.ncard) (𝓝[<] Y)
      (𝓝 (density i * Y^d - s.ncard)) := by
    exact (continuous_const.mul (continuous_id.pow d) |>.sub continuous_const).continuousWithinAt
  apply le_of_tendsto_of_tendsto ht
    (show Tendsto (fun x : ℝ => η * x^d + H) (𝓝[<] Y) (𝓝 (η * Y^d + H)) from
      (continuous_const.mul (continuous_id.pow d) |>.add continuous_const).continuousWithinAt)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds he)] with x hx hx'
  have hs : {v ∈ i | height v ≤ x} ⊆ s :=
    fun v hv => hl ⟨hv.1,hv.2.trans_lt hx⟩
  exact (sub_le_sub le_rfl (Nat.cast_le.mpr (ncard_le_ncard hs (hf.subset hu)))).trans
    (abs_sub_le_iff.mp (hc x (le_of_lt hx'))).2

end SharpDistanceProfilesRationalPointsSpheres
