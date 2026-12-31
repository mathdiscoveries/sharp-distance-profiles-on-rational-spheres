/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.CapLower

/-!
# Recovering equality of densities from one level of the tail law

Apply the disjoint cap formula to both congruence sets. The same area
factor multiplies their normalized counts, and it stays away from zero.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology
variable {B : Set (Fin (d+2) → ZMod N)}

theorem cap_count_product (u : primitive d) {T : ℝ} (hT : 0 < T)
    (hw : ∃ w, inWindow A 0 T w) :
    scaledCount {v | allowed A v} T *
      (T^d * (sigma d).real {x | dist x.val (direction u) ≤ (1/4)/T}) =
    1 - tail A 0 T (1/4) := by
  rw [(small_caps_count u hT (by norm_num : (0:ℝ) ≤ 1/4) hw).2 le_rfl,scaledCount,
    ← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  rfl

theorem equal_counts (hd : 1 ≤ d) (hN : 1 ≤ N)
    (ha : ∃ w, allowed A w) (hb : ∃ w, allowed B w) {a b c : ℝ}
    (hA : Tendsto (scaledCount {v | allowed A v}) atTop (𝓝 a))
    (hB : Tendsto (scaledCount {v | allowed B v}) atTop (𝓝 b))
    (h : Tendsto (fun T => tail A 0 T (1/4)) atTop (𝓝 c))
    (h' : Tendsto (fun T => tail B 0 T (1/4)) atTop (𝓝 c)) : a = b := by
  obtain ⟨δ,hδ,hc⟩ := cap_area_lower hd ha.choose
  have hρ : (0:ℝ) ∈ Ico 0 1 := ⟨le_rfl,zero_lt_one⟩
  have he : |a-b| * δ ≤ |c-c| := by
    apply le_of_tendsto_of_tendsto ((hA.sub hB).abs.mul_const δ) (h'.sub h).abs
    filter_upwards [hc,windows_nonempty hd hN ha hρ,windows_nonempty hd hN hb hρ]
      with T hT ha' hb'
    refine (mul_le_mul_of_nonneg_left hT (abs_nonneg _)).trans_eq ?_
    rw [← abs_of_pos (hδ.trans_le hT),← abs_mul,sub_mul,
      cap_count_product _ ha'.1 (ha'.2 0 (by simp)),
      cap_count_product _ hb'.1 (hb'.2 0 (by simp))]
    congr 1
    ring
  rw [sub_self,abs_zero] at he
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_left he hδ))

end SharpDistanceProfilesRationalPointsSpheres
