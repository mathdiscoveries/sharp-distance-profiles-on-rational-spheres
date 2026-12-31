/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.UniqueRay

/-!
# Three disjoint copies of a half shell

A boost pushes the half shell toward one pole, away from the tip.
Rotations move the resulting cap into the other half and the equatorial strip.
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

theorem shell_pack (hd : 1 ≤ d) (ν : Measure (Q d N))
    (hi : ∀ a : G d, ∀ E : Set (Q d N), MeasurableSet E →
        MeasurableSet (pullEvent a E) ∧ ν (pullEvent a E) = ν E)
    {r R : ℝ} (hr : (d+2 : ℝ)*(R*R) < 1) :
    let E := rayEvent (allClass d N)
    let H := E {y | r ≤ y (last d) ∧ y (last d) < R/10 ∧ y (axis d) ≤ 0}
    let B := E {y | r ≤ y (last d) ∧ y (last d) < R}
    ν H + ν H + ν H ≤ ν B := by
  intro E H B
  let A := {y : Ix d → ℝ | r ≤ y (last d) ∧ y (last d) < R}
  let P := {y ∈ A | 9*y (last d) ≤ 10*y (axis d)}
  let M := {y ∈ A | 10*y (axis d) ≤ -9*y (last d)}
  let S := {y ∈ A | |y (axis d)| ≤ y (last d)/2}
  have mA : MeasurableSet A :=
    (measurableSet_le measurable_const (measurable_pi_apply _)).inter
      (measurableSet_lt (measurable_pi_apply _) measurable_const)
  have mP : MeasurableSet P := mA.inter
    (measurableSet_le (f := fun y : Ix d → ℝ => 9*y (last d)) (g := fun y : Ix d → ℝ => 10*y (axis d)) (by fun_prop) (by fun_prop))
  have mM : MeasurableSet M := mA.inter
    (measurableSet_le (f := fun y : Ix d → ℝ => 10*y (axis d)) (g := fun y : Ix d → ℝ => -9*y (last d)) (by fun_prop) (by fun_prop))
  have mS : MeasurableSet S := mA.inter
    (measurableSet_le (f := fun y : Ix d → ℝ => |y (axis d)|) (g := fun y : Ix d → ℝ => y (last d)/2) (by fun_prop) (by fun_prop))
  have move {U V : Set (Ix d → ℝ)} (a : G d) (mv : MeasurableSet V)
      (h : ∀ y, future d y → y ∈ U → a.val *ᵥ y ∈ V) : ν (E U) ≤ ν (E V) := by
    rw [← (hi a _ (ray_event_measurable _ mv)).2]
    apply measure_mono
    rintro _ ⟨g,rfl,v,hv,he⟩
    exact (pull_ray_event a g V).mpr ⟨v,hv,h _ (ray_future g v) he⟩
  obtain ⟨a,ha⟩ := coordinate_boost hd (Fin.last d) (X := 10) (by norm_num)
  have hP : ν H ≤ ν (E P) := by
    apply move a mP
    rintro y hy ⟨h1,h2,h3⟩
    have h4 := (abs_le.mp (future_bound hy (axis d))).1
    simp only [P,A,mem_ofPred_eq]
    rw [(ha y).1,(ha y).2,ite_eq_left rfl]
    refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith [hy.1]
  obtain ⟨b,hb⟩ := flip_axis hd
  have hM : ν (E P) ≤ ν (E M) := by
    apply move b mM
    rintro y _ ⟨⟨h1,h2⟩,h3⟩
    simp only [M,A,mem_ofPred_eq]
    rw [(hb y).1,(hb y).2]
    exact ⟨⟨h1,h2⟩,by linarith⟩
  obtain ⟨c,hc⟩ := sideways hd
  have hS : ν (E P) ≤ ν (E S) := by
    apply move c mS
    rintro y hy ⟨⟨h1,h2⟩,h3⟩
    obtain ⟨he,hf⟩ := hc y hy h3
    simp only [S,A,mem_ofPred_eq]
    rw [he]
    exact ⟨⟨h1,h2⟩,hf⟩
  have dp : Disjoint (E P) (E M) := by
    refine short_disjoint hr (fun _ h => h.1.2.le) (fun _ h => h.1.2.le) ?_
    exact fun y hy hp hm => by linarith [hp.2,hm.2,hy.1]
  have ds : Disjoint (E P ∪ E M) (E S) := by
    rw [disjoint_union_left]
    constructor <;> refine short_disjoint hr (fun _ h => h.1.2.le) (fun _ h => h.1.2.le) ?_
    · exact fun y hy hp hs => by linarith [hp.2,(abs_le.mp hs.2).2,hy.1]
    · exact fun y hy hm hs => by linarith [hm.2,(abs_le.mp hs.2).1,hy.1]
  have sub {U : Set (Ix d → ℝ)} (h : U ⊆ A) : E U ⊆ B := by
    rintro _ ⟨g,rfl,v,hv,he⟩
    exact ⟨g,rfl,v,hv,h he⟩
  refine le_trans (add_le_add (add_le_add hP (hP.trans hM)) (hP.trans hS)) ?_
  rw [← measure_union dp (ray_event_measurable _ mM),← measure_union ds (ray_event_measurable _ mS)]
  exact measure_mono (union_subset (union_subset (sub (fun _ h => h.1))
    (sub (fun _ h => h.1))) (sub (fun _ h => h.1)))
end SharpDistanceProfilesRationalPointsSpheres
