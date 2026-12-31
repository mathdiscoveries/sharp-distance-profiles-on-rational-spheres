/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Action
public import SharpDistanceProfilesRationalPointsSpheres.Overlap
public import Mathlib.Data.Set.Finite.Lemmas

/-!
# Consecutive ratios of pairings

A quadratic subsequence forces the ratio of consecutive pairings to tend
to one. Thus every spectrum has a smallest ratio, and finitely many orbits
suffice for a global minimum.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open Topology

/-- Ratio of two successive elements in the increasing enumeration of an infinite
pairing set, with the index of the first element equal to zero. -/
def consecutive (B : Set ℕ) (n : ℕ) : ℝ :=
  (Nat.nth (· ∈ B) n : ℝ) / Nat.nth (· ∈ B) (n+1)

theorem ratio_bounds {v : primitive d} (hi : (spectrum A v).Infinite) (n : ℕ) :
    consecutive (spectrum A v) n ∈ Ioo (0 : ℝ) 1 := by
  let b := Nat.nth (· ∈ spectrum A v)
  have hm : StrictMono b := Nat.nth_strictMono (p := (· ∈ spectrum A v)) hi
  have hp (i : ℕ) : 0 < (b i : ℝ) := by
    have hx : b i ∈ spectrum A v := Nat.nth_mem_of_infinite (p := (· ∈ spectrum A v)) hi i
    exact Nat.cast_pos.mpr hx.1
  exact ⟨div_pos (hp n) (hp _), (div_lt_one (hp _)).mpr
    (Nat.cast_lt.mpr (hm (Nat.lt_succ_self n)))⟩

/-- The direction of the ratio is chosen to match the overlap threshold. -/
theorem ratio_limit (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    (v : primitive d) :
    Tendsto (consecutive (spectrum A v)) atTop (𝓝 1) := by
  have hi := spectrum_infinite hd hN ha v
  let b := Nat.nth (· ∈ spectrum A v)
  have hm : StrictMono b := Nat.nth_strictMono (p := (· ∈ spectrum A v)) hi
  refine tendsto_order.mpr ⟨?_,fun _ h => Eventually.of_forall fun n =>
    (ratio_bounds hi n).2.trans h⟩
  intro a ha'
  obtain ⟨t,ht,ht'⟩ := exists_between (max_lt (show (0 : ℝ) < 1 by norm_num) ha')
  let r := (t+1)/2
  have ht₀ : 0 < t := (le_max_left _ _).trans_lt ht
  have hta : a < t := (le_max_right _ _).trans_lt ht
  have hr₀ : 0 < r := by unfold r; linarith
  have hr' : r < 1 := by unfold r; linarith
  obtain ⟨X,_,hX⟩ := quadratic_window (show r ∈ Ico (0 : ℝ) 1 from ⟨hr₀.le,hr'⟩)
    (spectrum_quadratic hd hN ha v)
  obtain ⟨m,hm'⟩ := exists_nat_gt (X / r)
  filter_upwards [eventually_ge_atTop m] with n hn
  have hnb : (m : ℝ) < b (n+1) :=
    Nat.cast_lt.mpr ((Nat.lt_succ_of_le hn).trans_le (hm.id_le _))
  have hpos : 0 < (b (n+1) : ℝ) := lt_of_le_of_lt (Nat.cast_nonneg _) hnb
  have hl : X ≤ r * b (n+1) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hr₀).mp (hm'.trans hnb)).le
  obtain ⟨k,hk,hlo,hhi⟩ := hX _ hl
  have hlt : k < b (n+1) :=
    Nat.cast_lt (α := ℝ) |>.mp (hhi.trans_lt (mul_lt_of_lt_one_left hpos hr'))
  have hle : k ≤ b n := Nat.le_nth_of_lt_nth_succ (p := (· ∈ spectrum A v)) hlt hk
  have hr2 : r^2 ≤ consecutive (spectrum A v) n := by
    apply (le_div_iff₀ hpos).mpr
    rw [sq,mul_assoc]
    exact hlo.trans (Nat.cast_le.mpr hle)
  have h : a < r^2 := by unfold r; nlinarith [sq_nonneg (1-t)]
  exact h.trans_le hr2

/-- The threshold for an individual center is detected on a finite prefix. -/
theorem spectrum_minimum (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    (v : primitive d) :
    ∃ n, ∀ k, consecutive (spectrum A v) n ≤ consecutive (spectrum A v) k := by
  let f := consecutive (spectrum A v)
  have h : f 0 < 1 := (ratio_bounds (spectrum_infinite hd hN ha v) 0).2
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((ratio_limit hd hN ha v).eventually (lt_mem_nhds h))
  obtain ⟨n,_,hn⟩ := Set.exists_min_image (Iic m) f (finite_Iic _)
    ⟨0,Nat.zero_le _⟩
  refine ⟨n,fun k => ?_⟩
  rcases le_total k m with hkm|hkm
  · exact hn k hkm
  · exact (hn 0 (Nat.zero_le _)).trans (hm k hkm).le

end SharpDistanceProfilesRationalPointsSpheres
