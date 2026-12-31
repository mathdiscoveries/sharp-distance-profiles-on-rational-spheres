/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.LightCone

/-!
# Attainment of the limit infimum

The list at a larger threshold contains a minimizer whenever the quotient
variable is finite. This gives a description by closed inequalities on the cone.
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

theorem ratio_test {u w t : ℝ} (hu : 0 < u) (ht : 0 ≤ t) :
    ENNReal.ofReal (2 * Real.sqrt (w/u)) ≤ ENNReal.ofReal t ↔ 4*w ≤ t^2*u := by
  rw [ENNReal.ofReal_le_ofReal_iff ht,mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ)<2),
    Real.sqrt_le_left (by positivity),div_le_iff₀ hu]
  constructor <;> intro h <;> linarith

/-- The vertex exclusion supplies strict positivity even at fraction zero. -/
theorem hit_bounds {y : Ix d → ℝ} (hy : future d y) {t : ℝ}
    (hu : forward y ≤ 1) (hw : 4 * backward y ≤ t^2 * forward y) :
    0 < forward y ∧ y (last d) ≤ 1 + t^2/4 := by
  obtain ⟨h,k,e⟩ := null_coordinates hy
  constructor
  · by_contra! hn
    rw [le_antisymm hn h,mul_zero] at hw
    linarith [hy.1]
  · nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg t)]

theorem limit_attained {α t : ℝ} (ht : 0 ≤ t) (g : motions d)
    (hl : limitAt A α g ≤ ENNReal.ofReal t) :
    ∃ w : primitive d, allowed A w ∧ 0 < forward (rayImage g w) ∧
      α ≤ forward (rayImage g w) ∧ forward (rayImage g w) ≤ 1 ∧
      limitAt A α g = ENNReal.ofReal
        (2 * Real.sqrt (backward (rayImage g w) / forward (rayImage g w))) := by
  let U (w : primitive d) := forward (rayImage g w)
  let W (w : primitive d) := backward (rayImage g w)
  let F (w : primitive d) := ENNReal.ofReal (2 * Real.sqrt (W w / U w))
  let D := {w : primitive d | allowed A w ∧ (0 < U w ∧ α ≤ U w ∧ U w ≤ 1) ∧
    F w ≤ ENNReal.ofReal (t+1)}
  have hp : 0 < t+1 := by linarith
  obtain ⟨s,hs⟩ := ray_list g (1+(t+1)^2/4)
  have hf : D.Finite := s.finite_toSet.subset fun w hw =>
    hs.self_of_nhds w (hit_bounds (ray_future g w) hw.2.1.2.2
      ((ratio_test hw.2.1.1 hp.le).mp hw.2.2)).2
  change (⨅ w, ⨅ _ : allowed A w, ⨅ _ : 0 < U w ∧ α ≤ U w ∧ U w ≤ 1, F w)
    ≤ ENNReal.ofReal t at hl
  have hn : D.Nonempty := by
    have h := hl.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hp).mpr (lt_add_one t))
    simp only [iInf_lt_iff] at h
    obtain ⟨w,ha,hu,hw⟩ := h
    exact ⟨w,ha,hu,hw.le⟩
  obtain ⟨w,hw,hm⟩ := Set.exists_min_image D F hf hn
  refine ⟨w,hw.1,hw.2.1.1,hw.2.1.2.1,hw.2.1.2.2,le_antisymm ?_ ?_⟩
  · unfold limitAt
    exact iInf_le_of_le w (iInf_le_of_le hw.1 (iInf_le_of_le hw.2.1 le_rfl))
  · unfold limitAt
    refine le_iInf fun v => le_iInf fun ha => le_iInf fun hv => ?_
    rcases le_total (F v) (ENNReal.ofReal (t+1)) with h|h
    · exact hm v ⟨ha,hv,h⟩
    · exact hw.2.2.trans h

theorem limit_hit {α t : ℝ} (ht : 0 ≤ t) (g : motions d) :
    limitAt A α g ≤ ENNReal.ofReal t ↔
    ∃ w : primitive d, allowed A w ∧ α ≤ forward (rayImage g w) ∧
      forward (rayImage g w) ≤ 1 ∧ 4*backward (rayImage g w) ≤ t^2*forward (rayImage g w) := by
  constructor
  · intro h
    obtain ⟨w,ha,hp,hl,hu,he⟩ := limit_attained ht g h
    exact ⟨w,ha,hl,hu,(ratio_test hp ht).mp (he ▸ h)⟩
  · rintro ⟨w,ha,hl,hu,h⟩
    have hp := (hit_bounds (ray_future g w) hu h).1
    unfold limitAt
    exact iInf_le_of_le w (iInf_le_of_le ha (iInf_le_of_le ⟨hp,hl,hu⟩
      ((ratio_test hp ht).mpr h)))

end SharpDistanceProfilesRationalPointsSpheres
