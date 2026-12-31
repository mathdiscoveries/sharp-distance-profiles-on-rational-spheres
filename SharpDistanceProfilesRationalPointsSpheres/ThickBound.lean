/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.ShellPack

/-!
# Uniform bound for the thick part

Uniqueness makes the shell disjoint from all shorter rays. Comparing
the three copies with the two halves gives a bound independent of
the inner radius.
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
local notation "allClass" d:max N:max => (univ : Set (Ix d → ZMod N))

theorem thick_bound (hd : 1 ≤ d) (ν : Measure (Q d N))
    (hi : ∀ a : G d, ∀ E : Set (Q d N), MeasurableSet E →
        MeasurableSet (pullEvent a E) ∧ ν (pullEvent a E) = ν E)
    (hf : ∀ r : ℝ, 0 < r → ν (rayEvent (allClass d N) {y | y (last d) < r})ᶜ < ∞)
    {r R : ℝ} (hr : (d+2 : ℝ)*(R*R) < 1) (hR : 0 < R) (hp : 0 < r) :
    let T := fun t => (rayEvent (allClass d N) {y | y (last d) < t})ᶜ
    ν (T r) ≤ 3 * ν (T (R/10)) := by
  intro T
  by_cases h : R/10 ≤ r
  · have hs : T r ⊆ T (R/10) := by
      apply compl_subset_compl.mpr
      rintro _ ⟨g,rfl,v,hv,he⟩
      exact ⟨g,rfl,v,hv,lt_of_lt_of_le he h⟩
    exact (measure_mono hs).trans (le_mul_of_one_le_left' (by norm_num))
  push Not at h
  let U := {y : Ix d → ℝ | r ≤ y (last d) ∧ y (last d) < R/10 ∧ y (axis d) ≤ 0}
  let H := rayEvent (allClass d N) U
  let B := rayEvent (allClass d N) {y | r ≤ y (last d) ∧ y (last d) < R}
  have hm : MeasurableSet H := by
    apply ray_event_measurable
    exact (measurableSet_le measurable_const (measurable_pi_apply _)).inter
      ((measurableSet_lt (measurable_pi_apply _) measurable_const).inter
        (measurableSet_le (measurable_pi_apply _) measurable_const))
  have hB : B ⊆ T r := by
    apply Set.disjoint_left.mp
    refine short_disjoint hr (fun _ hh => hh.2.le) (fun _ hh =>
      le_trans (le_of_lt hh) (by linarith : r ≤ R)) ?_
    exact fun _ _ hy hz => (not_lt_of_ge hy.1) hz
  have hl : ν H + ν H + ν H ≤ ν (T r) := (shell_pack hd ν hi hr (r := r)).trans (measure_mono hB)
  obtain ⟨b,hb⟩ := flip_axis hd
  have hs : T r ⊆ (H ∪ pullEvent b H) ∪ T (R/10) := by
    intro q hq
    by_cases ht : q ∈ T (R/10)
    · exact Or.inr ht
    left
    obtain ⟨g,rfl,v,hv,he⟩ := (show q ∈ rayEvent (allClass d N) {y | y (last d) < R/10} from
      not_not.mp ht)
    have h1 : r ≤ rayImage g v (last d) := le_of_not_gt fun h' => hq ⟨g,rfl,v,hv,h'⟩
    rcases le_total (rayImage g v (axis d)) 0 with hn|hn
    · exact Or.inl ⟨g,rfl,v,hv,h1,he,hn⟩
    right
    apply (pull_ray_event b g U).mpr
    refine ⟨v,hv,?_⟩
    simp only [U,mem_ofPred_eq,(hb _).1,(hb _).2]
    exact ⟨h1,he,neg_nonpos.mpr hn⟩
  have hu : ν (T r) ≤ ν H + ν H + ν (T (R/10)) := by
    apply (measure_mono hs).trans
    apply (measure_union_le _ _).trans
    exact add_le_add (by simpa only [(hi b H hm).2] using measure_union_le (μ := ν) H (pullEvent b H)) le_rfl
  have fx : ν (T r) ≠ ∞ := (hf r hp).ne
  have fy : ν (T (R/10)) ≠ ∞ := (hf _ (by positivity)).ne
  have fz : ν H ≠ ∞ := ne_top_of_le_ne_top fx
    ((le_add_self.trans le_self_add).trans hl)
  rw [← ENNReal.toReal_le_toReal fx (ENNReal.mul_ne_top (by norm_num) fy)]
  apply (ENNReal.toReal_mono fx) at hl
  apply (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨fz,fz⟩,fy⟩)) at hu
  simp only [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨fz,fz⟩) fz,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨fz,fz⟩) fy,ENNReal.toReal_add fz fz] at hl hu
  rw [ENNReal.toReal_mul]
  norm_num
  linarith
end SharpDistanceProfilesRationalPointsSpheres
