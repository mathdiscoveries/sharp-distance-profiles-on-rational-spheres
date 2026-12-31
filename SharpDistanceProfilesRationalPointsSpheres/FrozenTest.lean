/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.TailOrbits
public import SharpDistanceProfilesRationalPointsSpheres.Frozen

/-!
# Fixed-level tests on a single orbit

The test in the square root of normalized height vanishes above one.
Use a larger height ceiling for quadrature so that an atom at the
endpoint is retained.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology

theorem radial_nonneg (d : ℕ) (B : Set ℕ) (α : ℝ) (e : Prop) (s : ℝ) :
    0 ≤ radialVolume d B α e s := by
  unfold radialVolume
  refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (kappa_pos d).le) ?_
  exact setIntegral_nonneg (measurableSet_Ici.inter
    (measurableSet_lt measurable_const (profile_continuous _ _ _).measurable))
    (fun _ h => pow_nonneg h.1 _)

theorem frozen_test (hd : 1 ≤ d) {i : Set (primitive d)}
    (hc : Tendsto (scaledCount i) atTop (𝓝 (density i))) {R α t : ℝ}
    {B : Set ℕ} (hr : Ici R ⊆ radial B α) (e : Prop) (ht : 0 ≤ t) :
    ∃ c : ℝ, Tendsto (fun T : ℝ =>
      ∑ v ∈ ((finite_section (d := d) T).toFinset.filter (· ∈ i)),
        (height v * T)^(-(d:ℝ)/2) *
          radialVolume d B α e (t * Real.sqrt (height v / T))) atTop (𝓝 c) := by
  let C := d * kappa d * ∫ r in Icc (0:ℝ) R, r ^ (d-1)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (kappa_pos d).le)
    (setIntegral_nonneg measurableSet_Icc fun _ h => pow_nonneg h.1 _)
  let f := fun s : ℝ => if s ≤ 1 then radialVolume d B α e (t*s) / s^d else 0
  have hn (s : ℝ) (hs : 0 < s) : 0 ≤ f s := by
    unfold f
    split
    · exact div_nonneg (radial_nonneg ..) (by positivity)
    exact le_rfl
  have hb (s : ℝ) (hs : 0 < s) : f s ≤ C / s^d := by
    unfold f
    split
    · exact div_le_div_of_nonneg_right (volume_cap hr _ (mul_nonneg ht hs.le)) (by positivity)
    exact div_nonneg hC (by positivity)
  have hm : AntitoneOn f (Ioi 0) := by
    intro s hs u _ hsu
    have hp : 0 < s := hs
    by_cases h : u ≤ 1
    · simp only [f,ite_eq_left h,ite_eq_left (hsu.trans h)]
      exact div_le_div₀ (radial_nonneg ..)
        (volume_antitone d hr id (mul_nonneg ht hp.le) (mul_le_mul_of_nonneg_left hsu ht))
        (pow_pos hp d) (pow_le_pow_left₀ hp.le hsu d)
    simpa only [f,ite_eq_right h] using hn s hp
  have hz (s : ℝ) (hs : 2 ≤ s) : f s = 0 := ite_eq_right (by linarith)
  have hi : IntegrableOn (fun s => s^(2*d-1) * f s) (Ioi 0) := by
    have hi' : IntegrableOn (fun s : ℝ => s^(d-1) * C) (Ioc 0 2) :=
      ((continuous_id.pow _).mul continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine ((hi'.integrable_indicator measurableSet_Ioc).integrableOn (s := Ioi 0)).mono' ?_ ?_
    · exact (measurable_id.pow_const _).aestronglyMeasurable.mul
        (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi hm).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hp : 0 < s := hs
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg hp.le _) (hn s hp))]
    by_cases hu : s ≤ 2
    · rw [indicator_of_mem (show s ∈ Ioc (0:ℝ) 2 from ⟨hp,hu⟩)]
      refine (mul_le_mul_of_nonneg_left (hb s hp) (by positivity : 0 ≤ s^(2*d-1))).trans ?_
      rw [show 2*d-1 = d-1+d by omega,pow_add]
      exact le_of_eq (by field_simp)
    rw [hz _ (le_of_not_ge hu),mul_zero,indicator_of_notMem (fun h => hu h.2)]
  refine ⟨density i * (2*d * ∫ s in Ioi (0:ℝ), s^(2*d-1) * f s),Metric.tendsto_nhds.2 ?_⟩
  intro ε he
  filter_upwards [height_quadrature hd hc (by norm_num : (0:ℝ) ≤ 2) hC he,
    eventually_gt_atTop (0:ℝ)] with T h hT
  have hx := h (4*T) (by linarith) f hm hn hb hz hi
  rw [Finset.sum_div] at hx
  rw [Real.dist_eq]
  refine lt_of_eq_of_lt ?_ hx
  congr 2
  let S := fun X => ((finite_section (d := d) X).toFinset.filter (· ∈ i))
  have hsub : S T ⊆ S (4*T) := by
    simp only [S,Finset.subset_iff, Finset.mem_filter,Finite.mem_toFinset,mem_ofPred_eq]
    exact fun v hv => ⟨hv.1.trans (by linarith),hv.2⟩
  refine Eq.trans (b := ∑ v ∈ S T, f (Real.sqrt (height v / T)) / T^d)
    (Finset.sum_congr rfl ?_) (Finset.sum_subset hsub ?_)
  · intro v hv
    have hh : height v ≤ T := (finite_section T).mem_toFinset.mp (Finset.mem_filter.mp hv).1
    have hs : Real.sqrt (height v / T) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt ((div_le_one hT).2 hh)
    have hp := ht_pos v
    simp only [f,ite_eq_left hs]
    simp only [root_factor v hT,Real.sqrt_div hp.le,div_pow]
    have heq : T^d = (Real.sqrt T)^d * (Real.sqrt T)^d := by
      rw [← mul_pow,Real.mul_self_sqrt hT.le]
    rw [heq]
    field_simp
  · intro v hv hv'
    have hh : T < height v := lt_of_not_ge fun h => hv' (Finset.mem_filter.mpr
      ⟨(finite_section T).mem_toFinset.mpr h,(Finset.mem_filter.mp hv).2⟩)
    have hs : 1 < Real.sqrt (height v / T) := by
      simpa using Real.sqrt_lt_sqrt zero_le_one ((one_lt_div hT).2 hh)
    simp only [f,ite_eq_right hs.not_ge,zero_div]

end SharpDistanceProfilesRationalPointsSpheres
