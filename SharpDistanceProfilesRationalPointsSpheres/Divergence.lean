/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.IntegerGaps
public import SharpDistanceProfilesRationalPointsSpheres.CoefficientOrder
public import Mathlib.Analysis.PSeries

/-!
# Divergence of the coefficient at the upper endpoint

First take any finite set of disjoint integer gaps and move the fraction
sufficiently close to one for all those gaps. The harmonic series then
gives divergence of the radial moment at each center. For the coefficient
it suffices to retain one positive orbit contribution.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology

theorem gap_sum (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    (v : primitive d) (s : Finset ℕ) :
    ∀ᶠ β in 𝓝[<] (1:ℝ), (1 / (2 * 8^(d+1))) * (∑ n ∈ s, 1 / ((n:ℝ)+1)) ≤
      ∫ r in Ici (0:ℝ), r^(d-1) * profile (spectrum A v) β False r ^ (d:ℝ) := by
  let R := fun n : ℕ => Real.sqrt (2 * (n:ℝ) + 1)
  let S := fun n => Icc (R n) (R n + 1/(8*R n))
  have hp (n) : 0 < R n := by unfold R; positivity
  have hsub (n) : S n ⊆ Ici (0:ℝ) := fun _ h => (hp n).le.trans h.1
  have hdis (n m : ℕ) (h : n < m) : Disjoint (S n) (S m) := by
    have hne : ((n+1:ℕ):ℝ) ≤ m := by exact_mod_cast h
    have hu := (integer_gap_width n (R := R n) rfl).2
    have hl : Real.sqrt (2 * ((n+1:ℕ):ℝ)) ≤ R m := Real.sqrt_le_sqrt (by linarith)
    have he : 0 < 1/(8*R n) := by have := hp n; positivity
    exact disjoint_left.mpr fun _ hx hy => by linarith [hx.2,hy.1]
  have hev : ∀ᶠ β in 𝓝[<] (1:ℝ), ∀ n ∈ s, ∀ B : Set ℕ, (radial B β).Nonempty →
      ∀ r ∈ S n, 1/(8*R n) ≤ profile B β False r :=
    (eventually_all_finset s).mpr fun n _ => integer_gap_eventually n rfl
  filter_upwards [hev, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with β h hβ h0
  change 0 < β at h0
  obtain ⟨U,_,hr⟩ := radial_ray hd hN ha v ⟨h0.le,hβ⟩
  have hu := hr β ⟨h0.le,le_rfl⟩
  have hn : (radial (spectrum A v) β).Nonempty := ⟨U,hu self_mem_Ici⟩
  let f := fun r : ℝ => r^(d-1) * profile (spectrum A v) β False r ^ (d:ℝ)
  have hi : IntegrableOn f (Ici 0) := moment_integrable d hu False (by positivity)
  have hf : 0 ≤ᵐ[volume.restrict (Ici (0:ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr'
    exact mul_nonneg (pow_nonneg (mem_Ici.mp hr') _) (Real.rpow_nonneg Metric.infDist_nonneg _)
  have hpair : (s : Set ℕ).Pairwise (fun i j => Disjoint (S i) (S j)) :=
    fun i _ j _ hij => (lt_or_gt_of_ne hij).elim (hdis i j) fun hh => (hdis j i hh).symm
  have hmono : (⋃ n ∈ s, S n) ⊆ Ici (0:ℝ) := iUnion₂_subset fun n _ => hsub n
  refine le_trans ?_ (setIntegral_mono_set hi hf (Eventually.of_forall fun _ hx => hmono hx))
  rw [integral_biUnion_finset s (fun _ _ => measurableSet_Icc) hpair
    (fun i _ => hi.mono_set (hsub i)),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn'
  apply integer_gap_mass hd n (R := R n) rfl (hi.mono_set (hsub n))
  intro r hrr
  dsimp [f]
  rw [Real.rpow_natCast]
  have hrn := hp n
  exact mul_le_mul (pow_le_pow_left₀ hrn.le hrr.1 _)
    (pow_le_pow_left₀ (by positivity) (h n hn' _ hn r hrr) _) (by positivity)
    (pow_nonneg (hsub n hrr) _)

theorem radial_diverges (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    (v : primitive d) :
    Tendsto (fun β => radialMoment d (spectrum A v) β False d) (𝓝[<] 1) atTop := by
  apply Tendsto.const_mul_atTop (mul_pos (by positivity : 0 < (d:ℝ)) (kappa_pos d))
  have ht := Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
    (by positivity : (0:ℝ) < 1 / (2 * 8^(d+1)))
  refine tendsto_atTop.2 fun x => ?_
  obtain ⟨m,hm⟩ := (ht.eventually (eventually_ge_atTop x)).exists
  exact (gap_sum hd hN ha v (Finset.range m)).mono fun _ he => le_trans hm he

theorem fixed_diverges (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    (hf : (range (orbit (d := d) N)).Finite)
    (hc : ∀ i ∈ range (orbit (d := d) N), 0 < density i) :
    Tendsto (fixedK A) (𝓝[<] 1) atTop := by
  obtain ⟨v,hv⟩ := ha
  have ha : ∃ w, allowed A w := ⟨v,hv⟩
  have : Finite (range (orbit (d := d) N)) := hf.to_subtype
  let i : range (orbit (d := d) N) := ⟨orbit N v,v,rfl⟩
  have hd' : 0 < (d:ℝ) := by positivity
  have ht := (((radial_diverges hd hN ha i.property.choose).atTop_div_const hd').const_mul_atTop
    (hc _ i.property)).const_mul_atTop (by positivity : 0 < 2 * (d:ℝ))
  refine tendsto_atTop_mono' _ ?_ ht
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with β hβ h0
  change 0 < β at h0
  have hb : β ∈ Ico (0:ℝ) 1 := ⟨h0.le,hβ⟩
  unfold fixedK tailK
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (Summable.le_tsum (i := i) Summable.of_finite ?_)
  · rw [fixed_orbit_integral hd hN ha _ hb]
    simp only [h0.ne',and_false,le_refl]
  · intro j _
    rw [fixed_orbit_integral hd hN ha _ hb]
    exact (mul_pos (hc _ j.property)
      (div_pos (radialMoment_pos hd hN ha hb hd' _ _) hd')).le

end SharpDistanceProfilesRationalPointsSpheres
