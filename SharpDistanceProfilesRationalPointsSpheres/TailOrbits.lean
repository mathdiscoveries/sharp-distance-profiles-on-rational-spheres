/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.OrbitTest
public import SharpDistanceProfilesRationalPointsSpheres.FiniteOrbits

/-!
# Height sums over the orbit partition

Rescale by X = T/t² and separate the primitive vectors by orbit, with
the lower endpoint retained in the indicator of each summand.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology

theorem orbit_fiber (i : ↥(range (orbit (d := d) N))) (v : primitive d) :
    (⟨orbit N v, v, rfl⟩ : ↥(range (orbit (d := d) N))) = i ↔ v ∈ i.val := by
  rw [Subtype.ext_iff]
  change orbit N v = i.val ↔ _
  constructor
  · intro h
    rw [← h]
    exact ⟨_, gamma_one d N, by simp⟩
  rw [← i.property.choose_spec]
  exact fun h => Subset.antisymm (orbit_subset h) (orbit_subset (orbit_back h))

theorem rescale_term (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {L T t : ℝ} (hT : 0 < T) (ht : 0 < t) {w v : primitive d}
    (hv : v ∈ orbit N w) (hvT : height v ≤ T) :
    let X := T/t^2
    let s := Real.sqrt (height v / X)
    radialVolume d (spectrum A w) (L/T)
        (allowed A w ∧ ENNReal.ofReal (L*t^2/T) ≤ ENNReal.ofReal (s^2)) s / s^d / X^d =
      t^d * ((height v*T)^(-(d:ℝ)/2) * radialVolume d (spectrum A v) (L/T)
        (inWindow A L T v) (t * Real.sqrt (height v / T))) := by
  intro X s
  have hp := ht_pos v
  have hs : s = t * Real.sqrt (height v / T) := by
    unfold s X
    rw [show height v / (T/t^2) = t^2 * (height v / T) by field_simp,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht.le]
  have he : (ENNReal.ofReal (L*t^2/T) ≤ ENNReal.ofReal (s^2)) ↔ L ≤ height v := by
    rw [ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),hs,mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨ha',hb⟩ := (orbit_spectra hd hN ha w).2 v hv
  have hfac : s * X = Real.sqrt (height v) * Real.sqrt T / t := by
    rw [hs,Real.sqrt_div hp.le]
    unfold X
    field_simp
    rw [Real.sq_sqrt hT.le]
  simp only [inWindow, hvT, and_true, ha', hb, he, root_factor v hT]
  rw [← div_mul_eq_div_div,← mul_pow,hfac,div_pow,mul_pow,hs]
  field_simp

theorem orbit_approximation (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    (hc : ∀ i ∈ range (orbit (d := d) N), Tendsto (scaledCount i) atTop (𝓝 (density i)))
    {ρ : ℝ} (hρ : ρ ∈ Ico (0:ℝ) 1) {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ T t : ℝ, R ≤ t → R*t^2 ≤ T → ∀ L ∈ Icc 0 (ρ*T),
      |t^d * tailSum A L T t - tailK A (L/T) (ENNReal.ofReal (L*t^2/T))| < ε := by
  let I := ↥(range (orbit (d := d) N))
  let _ : Fintype I := (finite_orbits d hN).fintype
  obtain ⟨B,hB,hb⟩ := uniform_ray hd hN ha (finite_orbits d hN) hρ
  let δ := ε / (Fintype.card I + 1 : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨Y,hY⟩ := eventually_atTop.1 (eventually_all.mpr
    (fun i : I => orbit_test (A := A) hd (hc i.val i.property) hB hδ))
  refine ⟨max (max 1 Y) B, le_max_of_le_left (le_max_left _ _), ?_⟩
  intro T t ht hT L hL
  have ht' : 0 < t := lt_of_lt_of_le zero_lt_one
    ((le_max_of_le_left (le_max_left _ _)).trans ht)
  have hT' : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hy : Y ≤ T/t^2 := (le_div_iff₀ (by positivity)).2 <|
    (mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_right _ _)) (sq_nonneg _)).trans hT
  have hu : T/t^2 * B^2 ≤ T := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB ((le_max_right _ _).trans ht) _) hT'.le
  have hβ : L/T ∈ Icc 0 ρ := ⟨div_nonneg hL.1 hT'.le,(div_le_iff₀ hT').2 hL.2⟩
  let g := fun v : primitive d => (⟨orbit N v,v,rfl⟩ : I)
  rw [tail_as_sum, ← Finset.sum_fiberwise _ g,tailK,tsum_fintype,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs ..) <|
    lt_of_le_of_lt (Finset.sum_le_sum (g := fun _ : I => δ) ?_) ?_
  · intro i _
    have H := hY _ hy i T hu (L/T) (ENNReal.ofReal (L*t^2/T)) i.property.choose
      (hb _ _ hβ)
    rw [Finset.sum_div] at H
    have hf : ((finite_section (d := d) T).toFinset.filter fun v => g v = i) =
        ((finite_section T).toFinset.filter (· ∈ i.val)) := by
      ext v
      simp only [Finset.mem_filter, g, orbit_fiber]
    rw [Finset.mul_sum, hf]
    refine le_trans (le_of_eq ?_) H.le
    congr 2
    · refine Finset.sum_congr rfl fun v hv => ?_
      obtain ⟨hh,hi⟩ := Finset.mem_filter.mp hv
      rw [← i.property.choose_spec] at hi
      exact (rescale_term hd hN ha hT' ht' hi ((finite_section T).mem_toFinset.mp hh)).symm
    · ring
  · simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,δ]
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith

end SharpDistanceProfilesRationalPointsSpheres
