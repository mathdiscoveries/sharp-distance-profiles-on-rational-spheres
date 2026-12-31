/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.TimeRatio
public import SharpDistanceProfilesRationalPointsSpheres.TimeNeighborhood

/-!
# Averaging a translated orbit count

Rotating each summand separately converts the action on directions
to a single random dilation of the height cutoff.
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
local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1
local notation "htg" g:max v:max => rayImage g v (last d)
local notation "dirg" g:max v:max => (WithLp.toLp 2 (fun i : Fin (d+1) => rayImage g v (Fin.castSucc i) / htg g v) : Space d)
local notation "cnt" N:max v:max g:max T:max => ((Set.ncard (Set.ofPred fun w => w ∈ orbit N v ∧ htg g w ≤ T) : ℝ) / T^d)

local notation "num" N:max v:max g:max T:max => (Set.ncard (Set.ofPred fun w => w ∈ orbit N v ∧ htg g w ≤ T) : ℝ)
local notation "rad" g:max => (Subtype.val (g : G d) *ᵥ u₊ d) (last d)

set_option maxHeartbeats 1600000
theorem averaged_count (ν: Measure (G d)) [IsProbabilityMeasure ν]
    (hk : ∀ k : G d, (∀ z, (k.val *ᵥ z) (last d) = z (last d)) →
      MeasurePreserving (fun a => a*k) ν ν)
    {b : ℝ} (hb : 0 < b) (hr : ∀ᵐ a ∂ν, b ≤ rad a)
    (hd : 1 ≤ d) (N : ℕ) (v : primitive d) (g : G d)
    {T : ℝ} (hT : 0 < T) :
    (∫ a, num N v (a*g) T ∂ν) = ∫ a, num N v g (T / rad a) ∂ν := by
  let s := (translated_finite g (T/b)).toFinset.filter (· ∈ orbit N v)
  let E := fun w : primitive d => {a : G d | htg g w ≤ T / rad a}
  have hm (w) : MeasurableSet (E w) :=
    measurableSet_le measurable_const (measurable_const.div radial_continuous.measurable)
  let f := fun w => (E w).indicator (fun _ => (1:ℝ))
  have hfi (w) : Integrable (f w) ν := (integrable_const _).indicator (hm w)
  have hor := orbit_rotate hd g
  let k := fun w => Classical.choose (hor w)
  have he (w) : ∀ z, ((k w).val *ᵥ z) (last d) = z (last d) := (hor w).choose_spec.1
  have he' (w) (a : G d) : htg (a*g) w = rad (a*k w) * htg g w := (hor w).choose_spec.2 a
  have ha : ∀ᵐ a ∂ν, ∀ w, b ≤ rad (a*k w) :=
    by
      rw [ae_all_iff]
      intro w
      exact (hk (k w) (he w)).quasiMeasurePreserving.ae hr
  have count (S : Set (primitive d)) (l : primitive d → G d)
      (e : ∀ w, w ∈ S ↔ w ∈ orbit N v ∧ l w ∈ E w)
      (h : ∀ w, b ≤ rad (l w)) : (S.ncard : ℝ) = ∑ w ∈ s, f w (l w) := by
    have hs : S = (↑(s.filter fun w => l w ∈ E w) : Set (primitive d)) := by
      ext w
      rw [e,Finset.mem_coe,Finset.mem_filter,show w ∈ s ↔ htg g w ≤ T/b ∧ w ∈ orbit N v by
        simp [s]]
      exact ⟨fun h' => ⟨⟨le_trans h'.2 (div_le_div_of_nonneg_left hT.le hb (h w)),h'.1⟩,h'.2⟩,
        fun h' => ⟨h'.1.2,h'.2⟩⟩
    rw [hs,ncard_coe_finset,← mul_one (↑(Finset.card _):ℝ),← nsmul_eq_mul,
      ← Finset.sum_const,Finset.sum_filter]
    simp only [f,Set.indicator]
  calc
    _ = ∫ a, ∑ w ∈ s, f w (a*k w) ∂ν := by
      apply integral_congr_ae
      filter_upwards [ha] with a h
      refine count _ (fun w => a*k w) ?_ h
      intro w
      simp only [mem_ofPred_eq,E,le_div_iff₀ (radial_pos _),he',mul_comm (rad (a*k w))]
    _ = ∫ a, ∑ w ∈ s, f w a ∂ν := by
      have ih (w) : Integrable (fun a => f w (a*k w)) ν :=
        (hk _ (he w)).integrable_comp_of_integrable (hfi w)
      rw [integral_finsetSum s (fun w _ => ih w),
        integral_finsetSum _ (fun w _ => hfi w)]
      refine Finset.sum_congr rfl fun w _ => ?_
      exact (hk _ (he w)).integral_comp (Homeomorph.mulRight (k w)).measurableEmbedding (f w)
    _ = _ := by
      symm
      apply integral_congr_ae
      filter_upwards [hr] with a h
      exact count _ (fun _ => a) (fun _ => Iff.rfl) (fun _ => h)


end SharpDistanceProfilesRationalPointsSpheres
