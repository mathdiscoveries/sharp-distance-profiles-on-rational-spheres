/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Peaks

/-!
# The maximum of the model on the sphere

For sufficiently large upper height, each positive peak can be realized
as a scaled chord. This gives a lower bound on the true covering radius.
An upper pointwise error estimate would give the other direction with
the same constant.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Sphere" d:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1

theorem scaled_chord (hd : 1 ≤ d) {T R r : ℝ} (hT : 0 < T) (hR : R^2 ≤ T)
    (hr : r ∈ Icc 0 R) (v : primitive d) :
    ∃ x : Sphere d, Real.sqrt (height v * T) * dist x.val (direction v) = r := by
  have hs := Real.sqrt_pos.mpr (mul_pos (ht_pos v) hT)
  have hlt : r ≤ Real.sqrt (height v * T) := hr.2.trans
    (Real.le_sqrt_of_sq_le (hR.trans (le_mul_of_one_le_left hT.le (ht_one v))))
  obtain ⟨x,hx⟩ := chord_exists hd v
    (show r / Real.sqrt (height v * T) ∈ Icc (0 : ℝ) 2 from
      ⟨div_nonneg hr.1 hs.le, ((div_le_one hs).mpr hlt).trans (by norm_num)⟩)
  exact ⟨x,by rw [hx,mul_div_cancel₀ _ hs.ne']⟩

/-- This step separates the optimization of the model from the approximation error. -/
theorem model_maximum (hd : 1 ≤ d) {T L R : ℝ} (hT : 0 < T) (hR : R^2 ≤ T)
    (hr : ∀ v, Ici R ⊆ radial (spectrum A v) (L/T))
    (hL : 0 ≤ L) (hw : ∃ w, inWindow A L T w)
    (peak : primitive d → ℝ) (P : ℝ)
    (hp : ∀ v, IsGreatest (profile (spectrum A v) (L/T) (inWindow A L T v) '' Ici 0)
      (peak v))
    (hP : IsGreatest (range fun v => peak v / Real.sqrt (height v)) P) :
    IsGreatest (range (model A L T)) (P / Real.sqrt T) := by
  have hub (x : Sphere d) : model A L T x ≤ P / Real.sqrt T := by
    apply (model_lower hL hw x).2.1.2
    rintro _ ⟨u,rfl⟩
    dsimp only
    have hle := (hp u).2
      (show profile (spectrum A u) (L/T) (inWindow A L T u)
        (Real.sqrt (height u*T) * dist x.val (direction u)) ∈ _ from
        ⟨_,mul_nonneg (Real.sqrt_nonneg _) dist_nonneg,rfl⟩)
    refine (div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _)).trans ?_
    rw [Real.sqrt_mul (ht_pos u).le,← div_div]
    exact div_le_div_of_nonneg_right (hP.2 ⟨u,rfl⟩) (Real.sqrt_nonneg _)
  refine ⟨?_,?_⟩
  · obtain ⟨v,hv⟩ := hP.1
    obtain ⟨r,hr₀,he⟩ := (hp v).1
    have hpv : 1/2 ≤ peak v := (profile_half v (hr v) (inWindow A L T v)).trans
      ((hp v).2 ⟨1/2,by norm_num,rfl⟩)
    have hrR : r ≤ R := by
      by_contra! h
      rw [profile_zero _ (hr v h.le)] at he
      linarith
    obtain ⟨x,hx⟩ := scaled_chord hd hT hR ⟨hr₀,hrR⟩ v
    refine ⟨x,?_⟩
    have hm := (model_lower hL hw x).2.1
    refine le_antisymm (hub x) ?_
    have h := hm.1 (mem_range_self v)
    dsimp only at hv
    rw [hx,he,Real.sqrt_mul (ht_pos v).le,← div_div,hv] at h
    exact h
  · rintro _ ⟨x,rfl⟩
    exact hub x

end SharpDistanceProfilesRationalPointsSpheres
