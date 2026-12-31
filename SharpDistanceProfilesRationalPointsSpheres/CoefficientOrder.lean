/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.RadialComparison

/-!
# Growth of the coefficient after the least ratio

Assume finitely many orbits with positive densities. A strict profile
comparison at a single center suffices for strict growth of the coefficient,
because spectra and permissions are constant along orbits.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

variable {α β : ℝ}

theorem fixed_order (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    (hf : (range (orbit (d := d) N)).Finite)
    (hc : ∀ i ∈ range (orbit (d := d) N), 0 < density i)
    (hα : 0 ≤ α) (hab : α < β) (hb : β < 1)
    (hs : ∃ (v : primitive d) (r : ℝ), 0 < r ∧
      profile (spectrum A v) α (allowed A v ∧ α = 0) r < profile (spectrum A v) β False r) :
    fixedK A α < fixedK A β := by
  have hβ := hα.trans_lt hab
  let I := range (orbit (d := d) N)
  have : Finite I := hf.to_subtype
  have hd' : 0 < (d:ℝ) := by positivity
  have hord (v : primitive d) :
      radialMoment d (spectrum A v) α (allowed A v ∧ α = 0) d ≤
        radialMoment d (spectrum A v) β False d ∧
      ((∃ r, 0 < r ∧ profile (spectrum A v) α (allowed A v ∧ α = 0) r <
        profile (spectrum A v) β False r) → radialMoment d (spectrum A v) α (allowed A v ∧ α = 0) d <
          radialMoment d (spectrum A v) β False d) := by
    obtain ⟨R,_,hr⟩ := radial_ray hd hN ha v ⟨hβ.le,hb⟩
    have hr' := hr β ⟨hβ.le,le_rfl⟩
    have le (r : ℝ) : profile (spectrum A v) α (allowed A v ∧ α = 0) r ≤
        profile (spectrum A v) β False r := by
      apply le_trans (profile_antitone (hr α ⟨hα,hab.le⟩)
        (fun h : False => h.elim) r)
      simp only [profile,ite_false]
      exact Metric.infDist_le_infDist_of_subset (radial_subset hα hab.le)
        ⟨R,hr' self_mem_Ici⟩
    exact radial_order hd hd' hr' hα hab.le le
  obtain ⟨v,r,hr,hlt⟩ := hs
  let i : I := ⟨orbit N v,v,rfl⟩
  have hu : v ∈ orbit N i.property.choose := by
    rw [i.property.choose_spec]
    exact ⟨1,gamma_one d N,Matrix.one_mulVec _⟩
  obtain ⟨he,hsp⟩ := (orbit_spectra hd hN ha _).2 v hu
  rw [he,hsp] at hlt
  unfold fixedK tailK
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply Summable.tsum_lt_tsum (i := i) _ _ Summable.of_finite Summable.of_finite
  · intro j
    apply mul_le_mul_of_nonneg_left _ (hc _ j.property).le
    rw [fixed_orbit_integral hd hN ha _ ⟨hα,hab.trans hb⟩,
      fixed_orbit_integral hd hN ha _ ⟨hβ.le,hb⟩]
    simp only [hβ.ne',and_false]
    exact div_le_div_of_nonneg_right (hord _).1 hd'.le
  · apply mul_lt_mul_of_pos_left _ (hc _ i.property)
    rw [fixed_orbit_integral hd hN ha _ ⟨hα,hab.trans hb⟩,
      fixed_orbit_integral hd hN ha _ ⟨hβ.le,hb⟩]
    simp only [hβ.ne',and_false]
    exact div_lt_div_of_pos_right ((hord _).2 ⟨r,hr,hlt⟩) hd'

theorem fixed_strict (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    (hf : (range (orbit (d := d) N)).Finite)
    (hc : ∀ i ∈ range (orbit (d := d) N), 0 < density i)
    {θ : ℝ} (hθ : θ ∈ ratios A) : StrictMonoOn (fixedK A) (Ico θ 1) := by
  obtain ⟨v,n,rfl⟩ := hθ
  have hi := spectrum_infinite hd hN ha v
  intro a h b hb hab
  have ha' := (ratio_bounds hi n).1.trans_le h.1
  apply fixed_order hd hN ha hf hc ha'.le hab hb.2
  have hβ := ha'.trans hab
  obtain ⟨R,_,hr⟩ := radial_ray hd hN ha v ⟨hβ.le,hb.2⟩
  refine ⟨v,?_⟩
  simp only [ha'.ne',and_false]
  exact profile_gap v hi ⟨R,hr b ⟨hβ.le,le_rfl⟩ self_mem_Ici⟩ n ha' hab hb.2 h.1

theorem fixed_above_zero (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    (hf : (range (orbit (d := d) N)).Finite)
    (hc : ∀ i ∈ range (orbit (d := d) N), 0 < density i) :
    ∀ α ∈ Ioo (0:ℝ) 1, fixedK A 0 < fixedK A α := by
  intro α hα
  apply fixed_order hd hN ha hf hc le_rfl hα.1 hα.2
  obtain ⟨v,hv⟩ := ha
  obtain ⟨R,_,hr⟩ := radial_ray hd hN ⟨v,hv⟩ v ⟨hα.1.le,hα.2⟩
  refine ⟨v,?_⟩
  simp only [hv,true_and,eq_self]
  exact center_gap v (hr α ⟨hα.1.le,le_rfl⟩)

end SharpDistanceProfilesRationalPointsSpheres
