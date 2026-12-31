/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Packing
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Absolute convergence of the height series

The packing estimate gives a geometric majorant after splitting into
dyadic intervals. This bound does not require orbit densities.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


theorem shell_bound {a : ℝ} (ha : a < 0) (n : ℕ) (s : Finset (primitive d))
    (hs : ∀ v ∈ s, (2:ℝ)^n ≤ height v ∧ height v < 2^(n+1)) :
    ∑ v ∈ s, height v ^ a ≤ 5^(d+1) * 2^d * ((2:ℝ)^((d:ℝ)+a))^n := by
  have hc := section_bound (m := 2^(n+1)) (by positivity) s (by
    intro v hv
    push_cast
    exact (hs _ hv).2.le)
  push_cast at hc
  calc
    _ ≤ ∑ _v ∈ s, ((2:ℝ)^n)^a := Finset.sum_le_sum fun v hv =>
      Real.rpow_le_rpow_of_nonpos (by positivity) (hs _ hv).1 ha.le
    _ = (s.card : ℝ) * ((2:ℝ)^n)^a := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 5^(d+1) * ((2:ℝ)^(n+1))^d * ((2:ℝ)^n)^a :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by
      rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2) n a,
        mul_comm (n:ℝ) a, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        Real.rpow_natCast, pow_succ (2:ℝ) n, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
        mul_comm n d]
      ring

theorem height_series {a : ℝ} (ha : (d:ℝ) + a < 0) :
    Summable (fun v : primitive d => height v ^ a) := by
  let q := (2:ℝ)^((d:ℝ)+a)
  let C : ℝ := 5^(d+1) * 2^d
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ha
  have hq0 : 0 ≤ q := by unfold q; positivity
  have hsum : Summable (fun n : ℕ => C * q^n) :=
    (summable_geometric_of_lt_one hq0 hq).mul_left C
  have hfin (n : ℕ) (s : Finset (primitive d)) (hs : ∀ v ∈ s, height v < 2^n) :
      ∑ v ∈ s, height v ^ a ≤ ∑ i ∈ Finset.range n, C * q^i := by
    induction n generalizing s with
    | zero =>
      have he : s = ∅ := Finset.eq_empty_of_forall_notMem fun v hv =>
        (not_lt_of_ge (ht_one v)) (by simpa using hs v hv)
      simp [he]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← Finset.sum_filter_add_sum_filter_not s
        (fun v => height v < 2^n)]
      apply add_le_add
      · exact ih _ (fun _ hv => (Finset.mem_filter.mp hv).2)
      · apply shell_bound (by linarith [Nat.cast_nonneg (α := ℝ) d] : a < 0)
        intro v hv
        obtain ⟨hm,hg⟩ := Finset.mem_filter.mp hv
        exact ⟨le_of_not_gt hg, hs _ hm⟩
  apply summable_of_sum_le (c := ∑' n : ℕ, C * q^n)
  · intro v
    exact Real.rpow_nonneg (ht_pos v).le _
  intro s
  obtain ⟨X,hX⟩ := (s.finite_toSet.image height).bddAbove
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt X (by norm_num : (1:ℝ) < 2)
  apply le_trans (hfin n s (fun v hv => lt_of_le_of_lt (hX ⟨v,hv,rfl⟩) hn))
  exact hsum.sum_le_tsum _ (fun _ _ => by unfold C; positivity)

end SharpDistanceProfilesRationalPointsSpheres
