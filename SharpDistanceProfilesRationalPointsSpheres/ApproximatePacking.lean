/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.ThickRepresentatives
public import SharpDistanceProfilesRationalPointsSpheres.ThickBound

/-!
# Packing with an additive error

Only three fixed motions are needed to estimate the mass of the cusp
from the mass on a compact part and the error of invariance.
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

theorem approximate_packing (hd : 1 ≤ d) (hN : 1 ≤ N) :
    ∃ (K : Set (G d)) (T : Set (Q d N)) (a b c : G d),
    IsCompact K ∧ MeasurableSet T ∧ T ⊆ (π₀ d N) '' K ∧
    ∀ (m : Set (Q d N) → ℝ) (δ : ℝ), 0 ≤ δ →
    (∀ U V, MeasurableSet U → MeasurableSet V → U ⊆ V → m U ≤ m V) →
    (∀ U V, MeasurableSet U → MeasurableSet V → m (U ∪ V) ≤ m U + m V) →
    (∀ U V, MeasurableSet U → MeasurableSet V → Disjoint U V → m (U ∪ V) = m U + m V) →
    (∀ g ∈ ({a,b,c} : Set (G d)), ∀ V, MeasurableSet V →
      MeasurableSet (pullEvent g V) ∧ m (pullEvent g V) ≤ m V + δ) →
    m univ ≤ 3 * m T + 13*δ := by
  let R := 1/((d:ℝ)+3)
  have hR : 0 < R := by unfold R; positivity
  have hr : (d+2 : ℝ)*(R*R) < 1 := by
    unfold R
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨K,hK,hrep⟩ := thick_representatives hd hN (show 0 < R/10 by positivity)
  obtain ⟨a,ha⟩ := coordinate_boost hd (Fin.last d) (X := 10) (by norm_num)
  obtain ⟨b,hb⟩ := flip_axis hd
  obtain ⟨c,hc⟩ := sideways hd
  let E := rayEvent (allClass d N)
  let T := (E {y | y (last d) < R/10})ᶜ
  have mt : MeasurableSet T := (ray_event_measurable _
    (measurableSet_lt (measurable_pi_apply _) measurable_const)).compl
  refine ⟨K,T,a,b,c,hK,mt,hrep,?_⟩
  intro m δ hδ mono sub add hi
  let r := (0:ℝ)
  let U := {y : Ix d → ℝ | r ≤ y (last d) ∧ y (last d) < R/10 ∧ y (axis d) ≤ 0}
  let H := E U
  have mh : MeasurableSet H := by
    apply ray_event_measurable
    exact (measurableSet_le measurable_const (measurable_pi_apply _)).inter
      ((measurableSet_lt (measurable_pi_apply _) measurable_const).inter
        (measurableSet_le (measurable_pi_apply _) measurable_const))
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

  have move {U V : Set (Ix d → ℝ)} {a' : G d} (hg : a' ∈ ({a,b,c} : Set (G d)))
      (mu : MeasurableSet U) (mv : MeasurableSet V)
      (h : ∀ y, future d y → y ∈ U → a'.val *ᵥ y ∈ V) : m (E U) ≤ m (E V) + δ := by
    obtain ⟨hv,hv'⟩ := hi a' hg _ (ray_event_measurable _ mv)
    refine le_trans (mono _ _ (ray_event_measurable _ mu) hv ?_) hv'
    rintro _ ⟨g,rfl,v,hv,he⟩
    exact (pull_ray_event a' g V).mpr ⟨v,hv,h _ (ray_future g v) he⟩
  have hP : m H ≤ m (E P) + δ := by
    apply move (a' := a) (by simp) (show MeasurableSet U from (measurableSet_le measurable_const (measurable_pi_apply _)).inter
      ((measurableSet_lt (measurable_pi_apply _) measurable_const).inter
        (measurableSet_le (measurable_pi_apply _) measurable_const))) mP
    rintro y hy ⟨h1,h2,h3⟩
    have h4 := (abs_le.mp (future_bound hy (axis d))).1
    simp only [P,A,mem_ofPred_eq]
    rw [(ha y).1,(ha y).2,ite_eq_left rfl]
    refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith [hy.1]
  have hM : m (E P) ≤ m (E M) + δ := by
    apply move (a' := b) (by simp) mP mM
    rintro y _ ⟨⟨h1,h2⟩,h3⟩
    simp only [M,A,mem_ofPred_eq]
    rw [(hb y).1,(hb y).2]
    exact ⟨⟨h1,h2⟩,by linarith⟩
  have hS : m (E P) ≤ m (E S) + δ := by
    apply move (a' := c) (by simp) mP mS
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

  have mm := ray_event_measurable (allClass d N) mM
  have mp := ray_event_measurable (allClass d N) mP
  have ms := ray_event_measurable (allClass d N) mS
  have hl := mono _ univ ((mp.union mm).union ms) MeasurableSet.univ (subset_univ _)
  rw [add _ _ (mp.union mm) ms ds,add _ _ mp mm dp] at hl
  have hs : univ ⊆ (H ∪ pullEvent b H) ∪ T := by
    intro q _
    by_cases ht : q ∈ T
    · exact Or.inr ht
    left
    obtain ⟨g,rfl,v,hv,he⟩ := (show q ∈ E {y | y (last d) < R/10} from not_not.mp ht)
    have h1 : r ≤ rayImage g v (last d) := (ray_future g v).1.le
    rcases le_total (rayImage g v (axis d)) 0 with hn|hn
    · exact Or.inl ⟨g,rfl,v,hv,h1,he,hn⟩
    right
    apply (pull_ray_event b g U).mpr
    refine ⟨v,hv,?_⟩
    simp only [U,mem_ofPred_eq,(hb _).1,(hb _).2]
    exact ⟨h1,he,neg_nonpos.mpr hn⟩

  obtain ⟨mb,hmb⟩ := hi b (by simp) H mh
  have hu := mono _ _ MeasurableSet.univ ((mh.union mb).union mt) hs
  linarith [sub _ _ (mh.union mb) mt,sub _ _ mh mb]

end SharpDistanceProfilesRationalPointsSpheres
