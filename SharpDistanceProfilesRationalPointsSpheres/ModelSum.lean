/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Separate

/-!
# Additivity for high model tails

Rewrite the model exceedance as a finite union and use separation
to obtain a sum of spherical probabilities with no overlap term.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

theorem event_scale (v : primitive d) {T : ℝ} (hT : 0 < T) (t : ℝ) :
    t/T * Real.sqrt (height v*T) = t * Real.sqrt (height v/T) := by
  have h := Real.sqrt_pos.mpr hT
  rw [Real.sqrt_mul (ht_pos v).le,Real.sqrt_div (ht_pos v).le]
  field_simp
  rw [Real.sq_sqrt hT.le]
  ring

theorem model_sum {R L T t : ℝ} (hT : 0 < T) (ht : 0 < t) (hR : 0 ≤ R)
    (htR : R ≤ t) (hlarge : 2*R^2 ≤ t) (hL : 0 ≤ L) (hw : ∃ w, inWindow A L T w)
    (hr : ∀ v, Ici R ⊆ radial (spectrum A v) (L/T)) :
    (sigma d).real {x | t/T < model A L T x} =
      ∑ v ∈ (finite_section (d := d) T).toFinset, (sigma d).real
        {x : Sphere d | t * Real.sqrt (height v / T) <
        profile (spectrum A v) (L/T) (inWindow A L T v)
          (Real.sqrt (height v*T) * dist x.val (direction v))} := by
  let E := fun v : primitive d => {x : Sphere d | t * Real.sqrt (height v / T) <
        profile (spectrum A v) (L/T) (inWindow A L T v)
          (Real.sqrt (height v*T) * dist x.val (direction v))}
  have hs (v : primitive d) (x : Sphere d) (hx : x ∈ E v) :=
    event_support (hr v) hR (mul_nonneg ht.le (Real.sqrt_nonneg (height v/T)))
      (mul_nonneg (Real.sqrt_nonneg (height v*T)) (dist_nonneg (x := x.val) (y := direction v))) hx
  have hu : {x | t/T < model A L T x} =
      ⋃ v ∈ (finite_section (d := d) T).toFinset, E v := by
    ext x
    obtain ⟨_,hm,_⟩ := model_lower hL hw x
    change t/T < model A L T x ↔ _
    constructor
    · intro hx
      by_contra hn
      apply hx.not_ge
      apply hm.2
      rintro _ ⟨v,rfl⟩
      have hv := ht_pos v
      dsimp only
      rw [div_le_iff₀ (by positivity),event_scale v hT]
      apply le_of_not_gt
      intro he
      have hcut := (hs v x he).1
      have hh : height v ≤ T := by
        by_contra! hgt
        have hroot : 1 ≤ Real.sqrt (height v/T) := by
          simpa using Real.sqrt_le_sqrt ((one_le_div hT).mpr hgt.le)
        exact hcut.not_ge (htR.trans (le_mul_of_one_le_right ht.le hroot))
      exact hn (mem_iUnion₂.mpr ⟨v,(finite_section T).mem_toFinset.mpr hh,he⟩)
    · intro hx
      obtain ⟨v,_,he⟩ := mem_iUnion₂.mp hx
      have hv := ht_pos v
      refine lt_of_lt_of_le ?_ (hm.1 (mem_range_self v))
      rw [lt_div_iff₀ (by positivity),event_scale v hT]
      exact he
  rw [hu]
  let := sigma_probability d
  apply measureReal_biUnion_finset
  · intro v _ w _ hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hne (separated_caps hT ht hR hlarge x.val
      (hs v x hx).1 (hs w x hy).1 (hs v x hx).2 (hs w x hy).2)
  · intro v _
    exact measurableSet_lt measurable_const
      ((profile_continuous _ _ _).comp
        (continuous_const.mul (continuous_subtype_val.dist continuous_const))).measurable
  · exact fun _ _ => measure_ne_top _ _

/-- Pass from the scaled true distance to the model before localizing the event. -/
theorem tail_bracket {C L T t : ℝ} (hT : 0 < T) (ht : 0 ≤ t)
    (he : ∀ x, nearest A L T x < ∞ ∧ 0 ≤ (nearest A L T x).toReal - model A L T x ∧
      (nearest A L T x).toReal - model A L T x ≤ C/T) :
    (sigma d).real {x | t/T < model A L T x} ≤ tail A L T t ∧
      tail A L T t ≤ (sigma d).real {x | (t-C)/T < model A L T x} := by
  let _ := sigma_probability d
  have hr (x : Sphere d) :
      ENNReal.ofReal t < ENNReal.ofReal T * nearest A L T x ↔
        t < T * (nearest A L T x).toReal := by
    rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (he x).1.ne),ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ht, ENNReal.toReal_ofReal hT.le]
  constructor
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx
    have h := (div_lt_iff₀ hT).mp
      (show t/T < (nearest A L T x).toReal from lt_of_lt_of_le hx (sub_nonneg.mp (he x).2.1))
    exact (hr x).mpr (by rwa [mul_comm])
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx
    have h := (hr x).mp hx
    have hb := (le_div_iff₀ hT).mp (he x).2.2
    exact (div_lt_iff₀ hT).mpr (by linarith)

end SharpDistanceProfilesRationalPointsSpheres
