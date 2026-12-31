/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Criterion
public import SharpDistanceProfilesRationalPointsSpheres.Dirichlet
public import SharpDistanceProfilesRationalPointsSpheres.Lift

/-!
# Polar competitors

At a maximum no signed permutation of a point at the largest polar height
can be closer than the polar value. Choose signs that make each scalar
product term nonnegative.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

theorem signed_cross {j : ℕ} (v : primitive 2) (hv : allowed (legClasses j) v)
    (x : Sphere 2) :
    ∃ w : primitive 2, allowed (legClasses j) w ∧ height w = height v ∧
      ∀ i : Fin 3, (w.val i.castSucc : ℝ)*x.val i = |(v.val i.castSucc : ℝ)*x.val i| := by
  let f (i : Fin 3) := if 0 ≤ (v.val i.castSucc : ℝ)*x.val i then
    v.val i.castSucc else -v.val i.castSucc
  have hf (i : Fin 3) : (f i)^2 = v.val i.castSucc ^ 2 := by
    unfold f
    split <;> simp
  have hd (i : Fin 3) (n : ℤ) : n ∣ f i ↔ n ∣ v.val i.castSucc := by
    unfold f
    split <;> simp
  let z := Fin.snoc (α := fun _ => ℤ) f (v.val (Fin.last 3))
  have ht : z (Fin.last 3) = v.val (Fin.last 3) := by simp only [z,Fin.snoc_last]
  have hs (i : Fin 3) : z i.castSucc = f i := by simp only [z,Fin.snoc_castSucc]
  have hz : z ∈ primitive 2 := by
    refine ⟨ht.symm ▸ v.property.1,?_,?_⟩
    · simp only [ht,hs,hf]
      exact v.property.2.1
    · intro n hn
      apply v.property.2.2 n
      intro l
      refine Fin.lastCases ?_ (fun i => ?_) l
      · exact ht ▸ hn (Fin.last 3)
      · simpa only [hs,hd] using hn i.castSucc
  refine ⟨⟨z,hz⟩,legs_allowed.mpr ?_,congrArg Int.cast ht,?_⟩
  · intro i hi
    exact legs_allowed.mp hv i ((hd i _).mp (hs i ▸ hi))
  intro i
  change (z i.castSucc : ℝ)*_ = _
  rw [hs]
  unfold f
  split
  · exact (abs_of_nonneg ‹_›).symm
  · rw [Int.cast_neg,neg_mul,abs_of_neg (lt_of_not_ge ‹_›)]

theorem polar_competitor {j H : ℕ} {L T : ℝ} (hH : 0 < (H:ℝ)) (hL : L ≤ H) (hT : (H:ℝ) ≤ T)
    (x : Sphere 2) (hx : Real.sqrt (2/(H:ℝ)) ≤ (nearest (legClasses j) L T x).toReal)
    (v : primitive 2) (hv : allowed (legClasses j) v) (he : height v = H)
    (p : Equiv.Perm (Fin 3)) :
    ∑ i : Fin 3, |(v.val i.castSucc : ℝ)*x.val (p i)| ≤ (H:ℝ)-1 := by
  obtain ⟨v',ht,hs⟩ := reorder_legs v p.symm
  have hv' : allowed (legClasses j) v' := legs_allowed.mpr (fun i => by rw [hs]; exact legs_allowed.mp hv _)
  obtain ⟨w,hw,hh,ha⟩ := signed_cross v' hv' x
  have hh' : height w = H := hh.trans ((congrArg Int.cast ht).trans he)
  have hl := hx.trans (nearest_le_point x (w := w) ⟨hw,by rwa [hh'],by rwa [hh']⟩)
  have hl' := (Real.sqrt_le_iff.mp hl).2
  have hc := chord_cross x w
  rw [hh',← Equiv.sum_comp p (fun i => (w.val i.castSucc : ℝ) * x.val i)] at hc
  simp only [ha,hs,Equiv.symm_apply_apply] at hc
  rw [hc]
  linarith [(div_le_iff₀ hH).mp hl']

end SharpDistanceProfilesRationalPointsSpheres
