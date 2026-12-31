/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.CapCompare
public import SharpDistanceProfilesRationalPointsSpheres.ModelSum

/-!
# Summing the two cap comparisons

Above the separation threshold the full profile sum bounds the corresponding
model probability at shifted levels, with an axial truncation factor on
the lower side. The sum vanishes past the support cutoff at height one.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

variable {R L T t : ℝ}

theorem model_bracket (hd : 1 ≤ d) (hT : 0 < T) (hT' : R^2 ≤ T)
    (ht : 0 < t) (hR : 0 ≤ R) (htR : R ≤ t) (hlarge : 2*R^2 ≤ t)
    (hL : 0 ≤ L) (hw : ∃ w, inWindow A L T w)
    (hr : ∀ v, Ici R ⊆ radial (spectrum A v) (L/T)) :
    (1-R^2/T)^(d+1) * tailSum A L T (t+R^2) ≤ (sigma d).real {x | t/T < model A L T x} ∧
      (sigma d).real {x | t/T < model A L T x} ≤ tailSum A L T (t-R^2) := by
  rw [model_sum hT ht hR htR hlarge hL hw hr,tail_as_sum,tail_as_sum,Finset.mul_sum]
  have h : R^2 ≤ t := by nlinarith
  constructor
  · apply Finset.sum_le_sum
    intro v _
    rw [← mul_assoc]
    exact (height_cap hd v hT (hr v) hT' h _).1
  · exact Finset.sum_le_sum fun v _ => (height_cap hd v hT (hr v) hT' h _).2

theorem tail_sum_nonneg (A : Set (Fin (d+2) → ZMod N)) (L t : ℝ) (hT : 0 < T) :
    0 ≤ tailSum A L T t := by
  rw [tail_as_sum]
  apply Finset.sum_nonneg
  intro v _
  have hv := ht_pos v
  have hk := kappa_pos d
  unfold radialVolume
  apply mul_nonneg (by positivity)
  apply mul_nonneg (by positivity)
  apply setIntegral_nonneg
  · exact measurableSet_Ici.inter
      (measurableSet_lt measurable_const (profile_continuous _ _ _).measurable)
  · exact fun r h => pow_nonneg h.1 _

theorem tail_sum_zero (hT : 0 < T) (hR : 0 ≤ R) (ht : R * Real.sqrt T ≤ t)
    (hr : ∀ v, Ici R ⊆ radial (spectrum A v) (L/T)) :
    tailSum A L T t = 0 := by
  rw [tail_as_sum]
  apply Finset.sum_eq_zero
  intro v _
  have hh : 1 ≤ Real.sqrt (height v) := by simpa using Real.sqrt_le_sqrt (ht_one v)
  have hcut : R ≤ t * Real.sqrt (height v/T) := by
    rw [Real.sqrt_div (ht_pos v).le,← mul_div_assoc,le_div_iff₀ (Real.sqrt_pos.mpr hT)]
    exact ht.trans (le_mul_of_one_le_right ((mul_nonneg hR (Real.sqrt_nonneg _)).trans ht) hh)
  rw [radialVolume_vanish (hr v) hR _ hcut,mul_zero]

end SharpDistanceProfilesRationalPointsSpheres
