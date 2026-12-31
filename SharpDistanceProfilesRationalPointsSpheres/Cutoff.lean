/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.TailEvents
public import SharpDistanceProfilesRationalPointsSpheres.TailCompare

/-!
# Common cutoff for the two tails

A witness for the event at the upper scale would have height below one.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

theorem common_cutoff {R L T C t : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hT : 1 ≤ T)
    (hC : 0 < C) (ht : (2*R+2*C)*Real.sqrt T ≤ t) (hw : ∃ w, inWindow A L T w)
    (hr : ∀ v, Ici R ⊆ radial (spectrum A v) (L/T))
    (hu : ∀ x : Sphere d, (nearest A L T x).toReal - model A L T x ≤ C/T) :
    tail A L T t = 0 ∧ tailSum A L T t = 0 := by
  have hs : 1 ≤ Real.sqrt T := Real.one_le_sqrt.mpr hT
  have h1 := (le_mul_of_one_le_right (by positivity : 0 ≤ 2*R+2*C) hs).trans ht
  have h2 : 2*C ≤ t := by linarith
  have h3 : 2*R*Real.sqrt T < t := by nlinarith
  have h4 := zero_lt_one.trans_le hT
  refine ⟨?_,tail_sum_zero h4 hR (by nlinarith [Real.sqrt_nonneg T]) hr⟩
  have hz : {x | ENNReal.ofReal t < ENNReal.ofReal T * nearest A L T x} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have ht0 : 0 < t := by linarith
    obtain ⟨v,hv,_⟩ := tail_witness hR hL h4 ht0 h2 hw hr x (hu x) hx
    exact (not_lt_of_ge ((Real.one_le_sqrt.mpr (ht_one v)).trans hv))
      ((div_lt_iff₀ ht0).mpr (by simpa using h3))
  rw [tail,hz,measureReal_empty]

end SharpDistanceProfilesRationalPointsSpheres
