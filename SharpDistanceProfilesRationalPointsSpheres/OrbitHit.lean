/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.QuotientLaw
public import SharpDistanceProfilesRationalPointsSpheres.Congruence

/-!
# Testing one congruence orbit on the quotient

Membership survives a change of representative. The three bounding
faces can be excluded simultaneously using the unrestricted ray test.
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
local notation "G" d:max => (motions d)
local notation "e₀" d:max => (Pi.single (last d) 1 : Ix d → ℝ)

local notation "Q" d:max N:max => Quotient (cosetRel d N)
local notation "π₀" d:max N:max => Quotient.mk (cosetRel d N)

local notation "trn" i:max => Fin.castSucc (Fin.castSucc i)
local notation "Vec" d:max => (Ix d → ℝ)
local notation "u₊" d:max => ((e₀ d) + Pi.single (axis d) 1 : Vec d)
local notation "u₋" d:max => ((e₀ d) - Pi.single (axis d) 1 : Vec d)


theorem orbit_hit (N : ℕ) (v : primitive d) (g : G d) (S : Set (Vec d)) :
    (∃ w ∈ orbit N v, rayImage ((π₀ d N) g).out w ∈ S) ↔
      ∃ w ∈ orbit N v, rayImage g w ∈ S := by
  have h (a b : G d) (e : (π₀ d N) a = (π₀ d N) b)
      (H : ∃ w ∈ orbit N v, rayImage b w ∈ S) : ∃ w ∈ orbit N v, rayImage a w ∈ S := by
    obtain ⟨w,ha,hw⟩ := H
    obtain ⟨c,hc,he⟩ := coset_factor e
    obtain ⟨u,hu,-⟩ := gamma_image hc w
    refine ⟨u,orbit_subset ha ⟨c,hc,hu⟩,?_⟩
    unfold rayImage at *
    rwa [← he,← mulVec_mulVec,hu] at hw
  exact ⟨h _ _ (Quotient.out_eq _).symm,h _ _ (Quotient.out_eq _)⟩

theorem orbit_hit_measurable (N : ℕ) (v : primitive d) {S : Set (Vec d)} (hs : MeasurableSet S) :
    MeasurableSet {q : Q d N | ∃ w ∈ orbit N v, rayImage q.out w ∈ S} := by
  apply measurableSet_quotient.mpr
  simp only [preimage_ofPred_eq,orbit_hit]
  simp_rw [ofPred_exists]
  apply MeasurableSet.iUnion
  intro w
  by_cases h : w ∈ orbit N v
  · simp only [h,true_and]
    exact (continuous_pi (ray_continuous w)).measurable hs
  · simp [h]

theorem orbit_hit_limit (hd : 1 ≤ d) (μ : Measure (Quotient (cosetRel d N))) [IsProbabilityMeasure μ]
    (hi : ∀ (a : motions d) (E : Set (Quotient (cosetRel d N))),
      MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E)
    (v : primitive d) (t : ℝ)
    (ν : ℝ → Measure (Q d N))
    (hop : ∀ U : Set (Q d N), IsOpen U → ∀ r : ℝ, r < μ.real U →
      ∀ᶠ T in (atTop : Filter ℝ), r < (ν T).real U)
    (hf : ∀ᶠ T in atTop, IsProbabilityMeasure (ν T)) :
    ∃ c : ℝ, Tendsto (fun T => (ν T).real {q | ∃ w ∈ orbit N v,
      rayImage q.out w ∈ moving 0 t T}) atTop (𝓝 c) := by
  let S := {y : Vec d | 0 ≤ forward y ∧ forward y ≤ 1 ∧ 4*backward y ≤ t^2*forward y}
  have hs : MeasurableSet S := by
    have hh : Continuous (forward (d := d)) := by unfold forward; fun_prop
    have hb : Continuous (backward (d := d)) := by unfold backward; fun_prop
    exact ((isClosed_le continuous_const hh).inter ((isClosed_le hh continuous_const).inter
      (isClosed_le (continuous_const.mul hb) (continuous_const.mul hh)))).measurableSet
  refine ⟨_,moving_probability μ ν hop hf
    (fun T => orbit_hit_measurable N v (moving_measurable d 0 t T))
    (orbit_hit_measurable N v hs) ?_⟩
  filter_upwards [faces_strict hd μ hi univ 0 t] with q hq
  apply project_eventual q (fun T => {z | (∃ w ∈ orbit N v, rayImage z.out w ∈ moving 0 t T) ↔
    ∃ w ∈ orbit N v, rayImage q.out w ∈ S})
  let g := q.out
  obtain ⟨s,hs⟩ := ray_list g (1+t^2/4)
  have he : ∀ᶠ p in 𝓝 g ×ˢ (atTop : Filter ℝ), ∀ w ∈ s,
      (rayImage p.1 w ∈ moving 0 t p.2 ↔ rayImage g w ∈ S) :=
    (eventually_all_finset s).mpr fun w _ => moving_stable g w (hq w (mem_univ _))
  filter_upwards [he,tendsto_fst.eventually hs] with p hp h
  simp only [orbit_hit]
  constructor
  · rintro ⟨w,ha,hw⟩
    exact ⟨w,ha,(hp w (h w (moving_bound (ray_future p.1 w) hw))).mp hw⟩
  · rintro ⟨w,ha,hl,hu,hw⟩
    have hm := hs.self_of_nhds w (hit_bounds (ray_future g w) hu hw).2
    exact ⟨w,ha,(hp w hm).mpr ⟨hl,hu,hw⟩⟩

end SharpDistanceProfilesRationalPointsSpheres
