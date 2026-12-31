/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Rigidity
public import SharpDistanceProfilesRationalPointsSpheres.BinaryProfile

/-!
# Localization of binary maxima

A sufficiently large model term has height one. Its center therefore has
just one nonzero coordinate and the profile bounds the scaled displacement.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

theorem unit_center {v : primitive 2} (hh : height v = 1) (x : Sphere 2) :
    ∃ i : Fin 3, 1-|x.val i| ≤ dist x.val (direction v)^2/2 := by
  have ht : v.val 3 = 1 := by
    change (v.val 3 : ℝ) = 1 at hh
    exact_mod_cast hh
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, v.val i.castSucc ≠ 0 := by
    by_contra! h
    have hn := v.property.2.1
    change v.val (Fin.last 3) = 1 at ht
    rw [ht] at hn
    simp [h] at hn
  let p := Equiv.swap (0:Fin 3) i
  have hp : p 0 = i := Equiv.swap_apply_left _ _
  have hn := three_legs v p
  rw [ht,hp] at hn
  have hl : 1 ≤ v.val i.castSucc ^ 2 := by
    have hl' : 0 < v.val i.castSucc^2 := sq_pos_of_ne_zero hi
    omega
  have hz : v.val (p 1).castSucc = 0 ∧ v.val (p 2).castSucc = 0 := by
    constructor <;> nlinarith [sq_nonneg (v.val (p 1).castSucc),sq_nonneg (v.val (p 2).castSucc)]
  rw [hz.1,hz.2] at hn
  have he := chord_cross x v
  rw [hh,one_mul,← Equiv.sum_comp p (fun l => (v.val l.castSucc : ℝ) * x.val l)] at he
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,hp] at he
  change (v.val i.castSucc:ℝ) * x.val i + ((v.val (p 1).castSucc:ℝ) * x.val (p 1) +
    (v.val (p 2).castSucc:ℝ) * x.val (p 2)) = _ at he
  simp only [hz.1,hz.2,Int.cast_zero,zero_mul,add_zero] at he
  refine ⟨i,?_⟩
  rcases sq_eq_one_iff.mp (show v.val i.castSucc ^ 2 = 1 by linarith) with hs|hs
  · rw [hs,Int.cast_one,one_mul] at he
    linarith [le_abs_self (x.val i)]
  · rw [hs,Int.cast_neg,Int.cast_one,neg_one_mul] at he
    linarith [neg_le_abs (x.val i)]

theorem localize {j H : ℕ} (hj : 3 ≤ j) {L T : ℝ} (hh : H ∈ polarHeights j T)
    (hL : L ≤ H) (hβ : L/T ∈ Ico (0:ℝ) 1)
    (x : Sphere 2) (hx : Real.sqrt (2/(H:ℝ)) ≤ (nearest (legClasses j) L T x).toReal)
    (v : primitive 2)
    (hv : (4/3) / Real.sqrt T <
      profile (spectrum (legClasses j) v) (L/T) (inWindow (legClasses j) L T v)
        (Real.sqrt (height v*T) * dist x.val (direction v)) / Real.sqrt (height v*T)) :
    x ∈ poles := by
  have hH : 0 < (H:ℝ) := by exact_mod_cast hh.1
  have hT := hH.trans_le hh.2.1
  have hh1 := ht_one v
  have hsq := Real.sq_sqrt (ht_pos v).le
  have hr : 1 ≤ Real.sqrt (height v) := by nlinarith [Real.sqrt_nonneg (height v)]
  rw [Real.sqrt_mul (ht_pos v).le,← div_div] at hv
  have h := (lt_div_iff₀ (by positivity : 0 < Real.sqrt (height v))).mp
    ((div_lt_div_iff_of_pos_right (Real.sqrt_pos_of_pos hT)).mp hv)
  have hb := h.trans_le (binary_profile hj v hβ _ (lt_trans (by linarith) h))
  have hr2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h2 : Real.sqrt 2 < 3/2 := by nlinarith
  have hd := dist_nonneg (x := x.val) (y := direction v)
  have hn : 0 ≤ Real.sqrt (height v) * Real.sqrt T * dist x.val (direction v) := by positivity
  have he : height v = 1 := by
    have hr' : Real.sqrt (height v) < 9/8 := by linarith
    have hl : height v < 2 := by nlinarith
    unfold height at hl hh1 ⊢
    have ha : v.val (Fin.last 3) < 2 := by exact_mod_cast hl
    have hb' : 1 ≤ v.val (Fin.last 3) := by exact_mod_cast hh1
    exact_mod_cast (show v.val (Fin.last 3) = 1 by omega)
  rw [he,Real.sqrt_one] at hb
  obtain ⟨i,hi⟩ := unit_center he x
  apply polar_rigidity hh hL x hx i
  have hsmall : Real.sqrt T * dist x.val (direction v) < 1/4 := by linarith
  have hs := pow_lt_pow_left₀ hsmall (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow,Real.sq_sqrt hT.le] at hs
  calc
    _ ≤ (H:ℝ)*(dist x.val (direction v)^2/2) := by gcongr
    _ ≤ T*(dist x.val (direction v)^2/2) := by gcongr; exact hh.2.1
    _ < _ := by linarith

theorem polar_margin {H T C : ℝ} (hH : 0 < H) (hT : H ≤ T)
    (hc : (24*C)^2 < T) : (4/3) / Real.sqrt T + C/T < Real.sqrt (2/H) := by
  have ht := hH.trans_le hT
  have hs := Real.sqrt_pos_of_pos ht
  have hs' := Real.sq_sqrt ht.le
  have h1 : 24*C < Real.sqrt T := by nlinarith
  have h2 : (4/3+1/24:ℝ) < Real.sqrt 2 := by
    have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have hp := Real.sqrt_nonneg 2
    nlinarith
  apply lt_of_lt_of_le _ (Real.sqrt_le_sqrt (show 2/T ≤ 2/H by gcongr))
  rw [Real.sqrt_div (by norm_num)]
  have h3 : C/T < (1/24)/Real.sqrt T := by
    rw [div_lt_div_iff₀ ht hs]
    nlinarith
  have h4 := div_lt_div_of_pos_right h2 hs
  rw [add_div] at h4
  exact lt_trans (add_lt_add_right h3 _) h4

end SharpDistanceProfilesRationalPointsSpheres
