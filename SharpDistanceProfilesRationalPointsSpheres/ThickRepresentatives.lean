/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.ThickMeasure
public import SharpDistanceProfilesRationalPointsSpheres.MeanStationary

/-!
# Compact representatives off the thin part

Use the same bounded frame as in the finite-volume argument.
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

local notation "ct" N:max v:max T:max q:max => num N v (Quotient.out (q : Q d N)) T
local notation "mf" N:max v:max μ:max T:max => (∫ q, ct N v T q ∂μ)

open TopologicalSpace MeasureTheory.Measure
local notation "av" V:max => (Measure.restrict (haarMeasure V) (V : Set (G d)))

local notation "allClass" d:max N:max => (univ : Set (Ix d → ZMod N))

theorem thick_representatives (hd : 1 ≤ d) (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r) :
    ∃ K : Set (G d), IsCompact K ∧
    (rayEvent (allClass d N) {y | y (last d) < r})ᶜ ⊆ (π₀ d N) '' K := by
  obtain ⟨u,_⟩ := transverse_pole hd
  let a := min (r/2) (1 / ((d : ℝ)+3))
  have ha : 0 < a := by unfold a; positivity
  have ha' : (d+2 : ℝ)*a < 1 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
    rw [← mul_div_assoc,mul_one]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have ha1 : a < 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨B,hB,h⟩ := bounded_frame (d+2) ha
  let X := {g : G d // ∀ z : Ix d → ℤ, z ≠ 0 → ∃ i, a ≤ |(g.val *ᵥ fun k => (z k : ℝ)) i|}
  choose M hm hb using fun g : X => h g.val.val (form_det g.val.property.2.1) g.property
  obtain ⟨C,_,hC⟩ := framed_time (fun g : X => g.val.val) M hN u hB
    (fun g => g.val.property.2.1) hm hb
  have hk : IsCompact {g : G d | ∀ i j, g.val i j ∈ Icc (-C) C} :=
    (motions_closed d).isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc.matrix
  refine ⟨_,hk,?_⟩
  intro q
  induction q using Quotient.inductionOn with
  | _ g =>
    intro hq
    have hs : ∀ z : Ix d → ℤ, z ≠ 0 → ∃ i, a ≤ |(g.val *ᵥ fun k => (z k : ℝ)) i| := by
      by_contra h'
      obtain ⟨v,hv⟩ := small_primitive g.property.2.1 ha' ha1 h'
      apply hq
      refine (ray_event_mk _ _).mpr ⟨v,mem_univ _,?_⟩
      exact lt_of_le_of_lt ((le_abs_self _).trans (hv (last d)))
        ((min_le_left _ _).trans_lt (half_lt_self hr))
    obtain ⟨b,hb',hbc⟩ := hC ⟨g,hs⟩
    refine ⟨g * (⟨b,hb'.1⟩ : G d),?_,coset_mul hb' g⟩
    intro i j
    exact abs_le.mp ((motion_entries _ i j).trans ((le_abs_self _).trans hbc))

end SharpDistanceProfilesRationalPointsSpheres
