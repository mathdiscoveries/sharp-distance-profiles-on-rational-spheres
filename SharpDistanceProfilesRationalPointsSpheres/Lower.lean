/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Directions

/-!
# Lower bound for the distance model

Each window point has scaled chord radius in the target radial set for
every center. The reverse triangle inequality then bounds each profile.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Sphere" d:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1
variable {L T : ℝ}

theorem scaled_radius (v w : primitive d) (hL : 0 ≤ L) (hw : inWindow A L T w) :
    Real.sqrt (height v * T) * dist (direction w) (direction v) ∈
      (if inWindow A L T v then insert 0 (radial (spectrum A v) (L/T))
        else radial (spectrum A v) (L/T)) := by
  by_cases he : v = w
  · subst v
    simp [hw]
  have ht := (ht_pos w).trans_le hw.2.2
  have hp := positive_pairing he
  let n := (pairing v w).toNat
  have hn : (n : ℤ) = pairing v w := Int.toNat_of_nonneg hp.le
  have hmem : n ∈ spectrum A v := ⟨by omega,w,hw.1,hn.symm⟩
  let R := Real.sqrt (height v * T) * dist (direction w) (direction v)
  have hr : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) dist_nonneg
  have hv := ht_pos v
  have hk := ht_pos w
  have hsq : R^2 * height w = 2 * (n : ℝ) * T := by
    dsimp [R]
    rw [mul_pow, Real.sq_sqrt (mul_pos hv ht).le, dist_comm, chord_pairing,
      ← hn, Int.cast_natCast]
    field_simp
  suffices h : R ∈ radial (spectrum A v) (L/T) by
    split
    · exact mem_insert_of_mem _ h
    · exact h
  refine ⟨n,hmem,?_,?_⟩
  · apply (Real.sqrt_le_iff).mpr
    refine ⟨hr, (mul_le_mul_iff_left₀ hk).mp ?_⟩
    rw [hsq]
    exact mul_le_mul_of_nonneg_left hw.2.2 (by positivity)
  by_cases hz : L = 0
  · exact Or.inl (by simp [hz])
  right
  have hb := div_pos (lt_of_le_of_ne hL (Ne.symm hz)) ht
  apply (le_div_iff₀ (Real.sqrt_pos.2 hb)).mpr
  apply (sq_le_sq₀ (mul_nonneg hr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
  rw [mul_pow, Real.sq_sqrt hb.le, Real.sq_sqrt (by positivity), ← mul_div_assoc,
    div_le_iff₀ ht, ← hsq]
  exact mul_le_mul_of_nonneg_left hw.2.1 (sq_nonneg _)

theorem model_lower (hL : 0 ≤ L) (h : ∃ w, inWindow A L T w) (x : Sphere d) :
    nearest A L T x < ∞ ∧
    IsLUB (range fun v : primitive d =>
      profile (spectrum A v) (L/T) (inWindow A L T v)
        (Real.sqrt (height v * T) * dist x.val (direction v)) / Real.sqrt (height v * T))
      (model A L T x) ∧
    0 ≤ (nearest A L T x).toReal - model A L T x := by
  obtain ⟨u, hu⟩ := h
  have ht := (ht_pos u).trans_le hu.2.2
  have hn : (direction '' {w | inWindow A L T w}).Nonempty := ⟨_,u,hu,rfl⟩
  let F := fun v : primitive d => profile (spectrum A v) (L/T) (inWindow A L T v)
    (Real.sqrt (height v * T) * dist x.val (direction v)) / Real.sqrt (height v * T)
  have hb : (nearest A L T x).toReal ∈ upperBounds (range F) := by
    rintro _ ⟨v,rfl⟩
    apply (Metric.le_infDist hn).mpr
    rintro _ ⟨w,hw,rfl⟩
    have hr := Real.sqrt_pos.mpr (mul_pos (ht_pos v) ht)
    apply (div_le_iff₀ hr).mpr
    refine (Metric.infDist_le_dist_of_mem (scaled_radius v w hL hw)).trans ?_
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hr, mul_comm (dist x.val (direction w))]
    exact mul_le_mul_of_nonneg_left (abs_dist_sub_le _ _ _) hr.le
  have hlub : IsLUB (range F) (model A L T x) :=
    isLUB_csSup ⟨_,u,rfl⟩ ⟨_,hb⟩
  exact ⟨lt_top_iff_ne_top.mpr (Metric.infEDist_ne_top hn), hlub, sub_nonneg.mpr (hlub.2 hb)⟩

end SharpDistanceProfilesRationalPointsSpheres
