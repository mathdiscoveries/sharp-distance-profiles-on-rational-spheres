/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Windows
public import SharpDistanceProfilesRationalPointsSpheres.CapSum

/-!
# Localizing a strict tail event

Above twice the error constant, a strict exceedance requires a
model contribution exceeding half the level. This bounds both
the height and the chord distance of a contributing center.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

theorem tail_witness {R L T C t : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hT : 0 < T)
    (ht : 0 < t) (ht' : 2*C ≤ t) (hw : ∃ w, inWindow A L T w)
    (hr : ∀ v, Ici R ⊆ radial (spectrum A v) (L/T))
    (x : Sphere d) (hu : (nearest A L T x).toReal - model A L T x ≤ C/T)
    (hx : ENNReal.ofReal t < ENNReal.ofReal T * nearest A L T x) :
    ∃ v : primitive d, Real.sqrt (height v) ≤ 2*R*Real.sqrt T/t ∧
      dist x.val (direction v) < R / Real.sqrt (height v*T) := by
  obtain ⟨hf,hm,_⟩ := model_lower hL hw x
  have he := ENNReal.toReal_strict_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.ne) hx
  rw [ENNReal.toReal_ofReal ht.le,ENNReal.toReal_mul,ENNReal.toReal_ofReal hT.le] at he
  have hl : t/(2*T) < model A L T x := by
    rw [div_lt_iff₀ (by positivity)]
    rw [le_div_iff₀ hT] at hu
    linarith
  by_contra! hn
  apply hl.not_ge
  apply hm.2
  rintro _ ⟨v,rfl⟩
  have hv := ht_pos v
  have hs := Real.sqrt_pos.mpr (mul_pos hv hT)
  have hr0 : 0 ≤ Real.sqrt (height v*T)*dist x.val (direction v) :=
    mul_nonneg hs.le dist_nonneg
  by_cases hy : Real.sqrt (height v) ≤ 2*R*Real.sqrt T/t
  · have h := hn v hy
    rw [div_le_iff₀ hs,mul_comm] at h
    dsimp only
    rw [profile_zero _ (hr v h),zero_div]
    positivity
  refine (div_le_div_of_nonneg_right (profile_bound (hr v) hR _ hr0) hs.le).trans ?_
  rw [div_le_div_iff₀ hs (by positivity),Real.sqrt_mul hv.le]
  rw [not_le,div_lt_iff₀ ht] at hy
  have h := mul_le_mul_of_nonneg_right hy.le (Real.sqrt_nonneg T)
  rw [mul_assoc (2*R),← sq,Real.sq_sqrt hT.le] at h
  linarith

theorem large_tail_bound (hd : 1 ≤ d) {R L T C t : ℝ} (hR : 0 < R)
    (hL : 0 ≤ L) (hT : 0 < T) (ht : 0 < t) (ht' : 2*C ≤ t)
    (hw : ∃ w, inWindow A L T w) (hr : ∀ v, Ici R ⊆ radial (spectrum A v) (L/T))
    (hu : ∀ x, (nearest A L T x).toReal - model A L T x ≤ C/T) :
    tail A L T t ≤ 2 * (5^(d+1) * 2^d) * (2*R)^d * (2^(d+1)*R^d) / t^d := by
  unfold tail
  refine (union_caps hd (show 0 ≤ 2*R*Real.sqrt T/t by positivity) hR hT _
    (fun x hx => tail_witness hR.le hL hT ht ht' hw hr x (hu x) hx)).trans ?_
  have hs := Real.sqrt_pos.mpr hT
  rw [div_pow,mul_pow (2*R),div_pow]
  exact le_of_eq (by field_simp)

end SharpDistanceProfilesRationalPointsSpheres
