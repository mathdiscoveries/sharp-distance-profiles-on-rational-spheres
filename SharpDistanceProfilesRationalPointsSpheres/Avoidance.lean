/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Faces
public import SharpDistanceProfilesRationalPointsSpheres.Moving
public import SharpDistanceProfilesRationalPointsSpheres.Projection

/-!
# Joint stability of the avoidance indicator

The finite list and strict faces give simultaneous control in the quotient
variable and the height parameter at almost every limit point.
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

theorem avoidance_stable (hd : 1 ≤ d) (μ : Measure (Quotient (cosetRel d N))) [IsProbabilityMeasure μ]
    (hi : ∀ (a : motions d) (E : Set (Quotient (cosetRel d N))),
      MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E)
    (A : Set (Ix d → ZMod N)) (α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ q ∂μ, ∀ᶠ p in 𝓝 q ×ˢ (atTop : Filter ℝ),
      p.1 ∉ rayEvent A (moving α t p.2) ↔ ENNReal.ofReal t < limitY A α q := by
  filter_upwards [faces_strict hd μ hi A α t] with q hq
  apply project_eventual q (fun T => {z | z ∉ rayEvent A (moving α t T) ↔
    ENNReal.ofReal t < limitY A α q})
  let g := q.out
  obtain ⟨s,hs⟩ := ray_list g (1+t^2/4)
  have he : ∀ᶠ p in 𝓝 g ×ˢ (atTop : Filter ℝ), ∀ w ∈ s, allowed A w →
      (rayImage p.1 w ∈ moving α t p.2 ↔
        α ≤ forward (rayImage g w) ∧ forward (rayImage g w) ≤ 1 ∧
        4 * backward (rayImage g w) ≤ t^2 * forward (rayImage g w)) := by
    refine (eventually_all_finset s).mpr fun w _ => ?_
    by_cases ha : allowed A w
    · exact (moving_stable g w (hq w ha)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (ha h).elim
  filter_upwards [he,tendsto_fst.eventually hs] with p hp h
  change Quotient.mk _ p.1 ∉ rayEvent A (moving α t p.2) ↔ ENNReal.ofReal t < limitAt A α g
  rw [← not_le,limit_hit ht,ray_event_mk,not_iff_not]
  constructor
  · rintro ⟨w,ha,hw⟩
    have hm := h w (moving_bound (ray_future p.1 w) hw)
    exact ⟨w,ha,(hp w hm ha).mp hw⟩
  · rintro ⟨w,ha,hl,hu,hw⟩
    have hm := hs.self_of_nhds w (hit_bounds (ray_future g w) hu hw).2
    exact ⟨w,ha,(hp w hm ha).mpr ⟨hl,hu,hw⟩⟩

end SharpDistanceProfilesRationalPointsSpheres
