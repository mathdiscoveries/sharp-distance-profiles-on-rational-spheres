/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.CapCompare
public import SharpDistanceProfilesRationalPointsSpheres.Bands

/-!
# Local cap asymptotics by comparison of cones

Use the radial set [2,∞) to represent a cap by a strict profile event.
A shift of one in the scaled threshold encloses the closed boundary.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1
open scoped Topology

theorem test_interval : radial {2} 0 = Ici 2 := by
  ext r
  simp [radial]

theorem cap_test {s r : ℝ} (hs : 0 ≤ s) : s < profile {2} 0 False r ↔ r < 2-s := by
  by_cases h : 2 ≤ r
  · rw [profile_zero False (show r ∈ radial {2} 0 by rw [test_interval]; exact h)]
    constructor <;> intro <;> linarith
  simp only [profile,ite_false,test_interval]
  have he : Metric.infDist r (Ici (2:ℝ)) = 2-r := by
    apply le_antisymm
    · simpa [Real.dist_eq,abs_of_nonpos (by linarith : r-2 ≤ 0)] using
        (Metric.infDist_le_dist_of_mem (x := r) (show (2:ℝ) ∈ Ici 2 by simp))
    apply (Metric.le_infDist (show (Ici (2:ℝ)).Nonempty from ⟨2,le_rfl⟩)).mpr
    intro y hy
    rw [Real.dist_eq]
    linarith [neg_le_abs (r-y),mem_Ici.mp hy]
  rw [he]
  constructor <;> intro <;> linarith

theorem cap_squeeze (hd : 1 ≤ d) (u : primitive d) :
    let V := radialVolume d {2} 0 False (7/4)
    ∃ C : ℝ, ∀ᶠ T in (atTop : Filter ℝ),
      let z := T^d * (sigma d).real {x | dist x.val (direction u) ≤ (1/4)/T}
      (1-(2/T)^2)^(d+1) * (V-C*(4/T)) ≤ z ∧ z ≤ V+C*(5/T) := by
  intro V
  have := sigma_probability d
  have hr : Ici 2 ⊆ radial {2} 0 := test_interval.ge
  obtain ⟨C,-,hv⟩ := volume_shift d (show (0:ℝ) ≤ 2 by norm_num)
  refine ⟨C,?_⟩
  filter_upwards [eventually_ge_atTop (10:ℝ)] with T hT
  have ht : 0 < T := by linarith
  have hh : 0 ≤ 1-(2/T)^2 := by
    have h : 2/T ≤ 1 := (div_le_iff₀ ht).mpr (by linarith)
    nlinarith [show 0 ≤ 2/T by positivity]
  have H := fun t (ht' : (2:ℝ)^2 ≤ t) => cap_compare hd (direction_norm u)
    hr ht (show 0 < T⁻¹ by positivity) (mul_inv_cancel₀ ht.ne').ge (by linarith) ht' hh le_rfl False
  have h1 := (H (7/4*T) (by linarith)).1
  have h2 := (H (7/4*T-1) (by linarith)).2
  have ht1 : (7/4*T + 2^2)*T⁻¹ = 7/4+4/T := by field_simp; ring
  have ht2 : (7/4*T-1 - 2^2)*T⁻¹ = 7/4-5/T := by field_simp; ring
  rw [ht1] at h1
  rw [ht2] at h2
  have hp : 0 < T^d := by positivity
  have ht3 : 0 ≤ 7/4-5/T := sub_nonneg.mpr ((div_le_iff₀ ht).mpr (by linarith))
  constructor
  · have he := hv {2} 0 hr False (7/4) (7/4+4/T) (by norm_num) (by simp; positivity)
    rw [add_sub_cancel_left] at he
    apply le_trans (mul_le_mul_of_nonneg_left (show V-C*(4/T) ≤
      radialVolume d {2} 0 False (7/4+4/T) by unfold V; linarith) (pow_nonneg hh (d+1)))
    rw [← div_le_iff₀' hp,div_eq_mul_inv,mul_right_comm]
    apply h1.trans
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx
    have h := (cap_test (by positivity)).mp hx
    rw [mem_ofPred_eq,le_div_iff₀ ht]
    rw [show 7/4*T*T⁻¹ = 7/4 by field_simp] at h
    linarith
  · have he := hv {2} 0 hr False (7/4-5/T) (7/4) ht3 (by simp; positivity)
    rw [sub_sub_cancel] at he
    apply le_trans _ (show radialVolume d {2} 0 False (7/4-5/T) ≤ V+C*(5/T)
      by unfold V; linarith)
    rw [← le_div_iff₀' hp]
    conv_rhs => rw [div_eq_inv_mul]
    apply le_trans _ h2
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx
    have h := (le_div_iff₀ ht).mp (show dist x.val (direction u) ≤ _ from hx)
    rw [mem_ofPred_eq]
    apply (cap_test (mul_nonneg (by linarith : (0:ℝ) ≤ 7/4*T-1) (by positivity : 0 ≤ T⁻¹))).mpr
    rw [show (7/4*T-1)*T⁻¹ = 7/4-T⁻¹ by field_simp]
    linarith [inv_pos.mpr ht]

end SharpDistanceProfilesRationalPointsSpheres
