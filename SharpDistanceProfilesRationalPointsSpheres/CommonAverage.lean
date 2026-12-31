/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.AverageSquare
public import SharpDistanceProfilesRationalPointsSpheres.AverageShift

/-!
# Comparing two starting points through a common average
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

local notation "osc" b:max V:max f:max q:max =>
  (∫ a, (f (b a q) - f q)^2 ∂(av V))
local notation "avg" b:max V:max f:max q:max => (∫ a, f (b a q) ∂(av V))
local notation "volRatio" U:max V:max => (Measure.real (haarMeasure U) (V : Set (G d)))

theorem common_average (hd : 1 ≤ d) {b : G d → Q d N → Q d N} (hc : Continuous (Function.uncurry b))
    (hπ : ∀ g h : G d, b g ((π₀ d N) h) = (π₀ d N) (g*h))
    (U V : PositiveCompacts (G d)) {f : Q d N → ℝ} (hm : Measurable f)
    {B : ℝ} (hb : ∀ q, |f q| ≤ B) (g : G d) (h : ∀ a ∈ U, a*g ∈ V) (q : Q d N) :
    (avg b U f (b g q) - f q)^2 ≤ volRatio U V * osc b V f q := by
  have := average_probability U
  have := average_probability V
  let F := fun a => f (b a q) - f q
  have hv : Measurable F := (hm.comp (hc.measurable.comp
    (measurable_id.prodMk measurable_const))).sub measurable_const
  have hh (a) : |F a| ≤ B+B := (abs_sub _ _).trans (add_le_add (hb _) (hb _))
  have he (a) : b (a*g) q = b a (b g q) := by
    induction q using Quotient.inductionOn with
    | _ x => simp only [hπ,mul_assoc]
  have e : (∫ a, F (a*g) ∂(av U)) = avg b U f (b g q) - f q := by
    simp only [F,he]
    have hi : Integrable (fun a => f (b a (b g q))) (av U) :=
      bounded_int (hm.comp (hc.measurable.comp (measurable_id.prodMk measurable_const)))
        (fun _ => hb _)
    rw [integral_sub hi (integrable_const _)]
    simp
  rw [← e]
  exact (average_square (av U) (hv.comp (measurable_mul_const g)) (fun _ => hh _)).trans
    (average_shift hd U V g h (square_int hv hh) (fun _ => sq_nonneg _))

end SharpDistanceProfilesRationalPointsSpheres
