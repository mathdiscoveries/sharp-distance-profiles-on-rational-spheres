/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.SmallCaps
public import SharpDistanceProfilesRationalPointsSpheres.Main

/-!
# A lower bound on cap area at the counting scale

Apply the uniform tail estimate at a larger height with a correspondingly
larger threshold. The caps at that height cover at least half the sphere.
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

theorem cap_area_lower (hd : 1 ≤ d) (u : primitive d) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ T in (atTop : Filter ℝ),
      b ≤ T^d * (sigma d).real {x | dist x.val (direction u) ≤ (1/4)/T} := by
  let A : Set (Fin (d+2) → ZMod 1) := univ
  have ha : ∃ v, allowed A v := ⟨u,mem_univ _⟩
  have hρ : (0:ℝ) ∈ Ico 0 1 := ⟨le_rfl,zero_lt_one⟩
  obtain ⟨B,hB,h⟩ := uniform_decay hd le_rfl ha hρ
  have hb : 0 < B := zero_lt_one.trans_le hB
  refine ⟨(1/2) / (5^(d+1)*(8*B)^d),by positivity,?_⟩
  have ht : Tendsto (fun T : ℝ => 8 * B * T) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually h,
    ht.eventually (windows_nonempty hd le_rfl ha hρ)] with T hT hT' hw
  have hh := hT' 0 ⟨le_rfl,by simp⟩ (2*B) (by positivity)
  rw [max_eq_right (by linarith : 1 ≤ 2 * B)] at hh
  have hpow : 2*B ≤ (2*B)^d := le_self_pow₀ (by linarith) (by omega)
  have he := (small_caps_count u hw.1 (by positivity : 0 ≤ 2*B) (hw.2 0 (by simp))).1
  have he' : 2 * B / (8 * B * T) = (1/4)/T := by field_simp; ring
  rw [he'] at he
  rw [div_le_iff₀ (by positivity)]
  have he₂ := height_count {v | allowed A v ∧ height v ≤ 8*B*T} hw.1.le (fun _ hh => hh.2)
  refine le_trans ?_ ((he.trans (mul_le_mul_of_nonneg_right he₂ measureReal_nonneg)).trans_eq ?_)
  · have hu := (div_le_iff₀ (by positivity : 0 < (2*B)^d)).mpr
      (show B ≤ 1/2 * (2*B)^d by linarith)
    linarith
  · rw [mul_pow (8*B)]; ring

end SharpDistanceProfilesRationalPointsSpheres
