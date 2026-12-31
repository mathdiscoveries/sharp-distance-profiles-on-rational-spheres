/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.ProfilesTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-!
# Parameter witnesses and tests

The level-eight examples distinguish an excluded pole from a permitted direction.
The quotient tests use the identity and a spatial half turn. Empty permission is
also tested to check the extended infima and the behavior of the auxiliary formulas
outside the theorem's domain.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres.Sanity

open Filter Topology MeasureTheory Set
open scoped Classical ENNReal

local notation "S₂" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "all8" => (univ : Set (Fin 4 → ZMod 8))
local notation "none8" => (∅ : Set (Fin 4 → ZMod 8))

theorem primitive_positive : ![1,2,2,3] ∈ primitive 2 := by
  refine ⟨by decide, by decide, ?_⟩
  intro n hn
  have h : (n : ℤ) ∣ 1 := hn 0
  exact Nat.eq_one_of_dvd_one (by exact_mod_cast h)

theorem primitive_negative : ![2,0,0,2] ∉ primitive 2 := by
  intro h
  have ht := h.2.2 2 (by decide)
  contradiction

/-- The test vector with nonzero legs modulo eight. -/
def sample : primitive 2 := ⟨![1,2,2,3], primitive_positive⟩

/-- The height-one center on the first axis. -/
def axis : primitive 2 := by
  refine ⟨![1,0,0,1], by decide, by decide, ?_⟩
  intro n hn
  have h : (n : ℤ) ∣ 1 := hn 0
  exact Nat.eq_one_of_dvd_one (by exact_mod_cast h)

theorem allowed_positive : allowed (legClasses 3) sample := by
  change ∀ i : Fin 3, (sample.val i.castSucc : ZMod (2^3)) ≠ 0
  decide

theorem allowed_negative : ¬ allowed (legClasses 3) axis := by
  intro h
  exact h 1 (by decide)

theorem sharp_distance_profiles_rational_spheres_nonvacuous :
    ∃ d N : ℕ, ∃ _ : 1 ≤ d, ∃ _ : 1 ≤ N,
    ∃ A : Set (Fin (d+2) → ZMod N), ∃ _ : A.Nonempty ∧ ∃ v : primitive d, allowed A v,
    ∃ ρ : ℝ, ∃ _ : 0 < ρ, ∃ _ : ρ < 1, True :=
  ⟨2, 2^3, by decide, by decide, legClasses 3,
    ⟨⟨_, allowed_positive⟩, sample, allowed_positive⟩, 1/2, by norm_num, by norm_num, trivial⟩

theorem lorentz_positive : lorentz 1 ![1,0,1] ![0,1,1] = 1 := by
  norm_num [lorentz, Fin.sum_univ_succ, Fin.last, Fin.castSucc]

theorem lorentz_negative : lorentz 1 ![1,0,0] ![1,0,0] ≠ 1 := by
  norm_num [lorentz, Fin.sum_univ_succ, Fin.last, Fin.castSucc]

theorem future_positive : future 1 ![1,0,1] := by
  norm_num [future, lorentz, Fin.sum_univ_succ, Fin.last, Fin.castSucc]

theorem future_negative : ¬ future 1 ![1,0,-1] := by
  intro h
  have : (0 : ℝ) < -1 := h.1
  norm_num at this

theorem height_positive : height sample = 3 := by
  change ((3 : ℤ) : ℝ) = 3
  norm_num

theorem height_negative : height axis ≠ 3 := by
  change ((1 : ℤ) : ℝ) ≠ 3
  norm_num

theorem direction_positive : direction axis 0 = 1 := by
  change ((1 : ℤ) : ℝ) / ((1 : ℤ) : ℝ) = 1
  norm_num

theorem direction_negative : direction sample 0 ≠ 1 := by
  change ((1 : ℤ) : ℝ) / ((3 : ℤ) : ℝ) ≠ 1
  norm_num

theorem motions_positive (d : ℕ) : (1 : Matrix (Fin (d+2)) (Fin (d+2)) ℝ) ∈ motions d := by
  simp [motions]

theorem motions_negative : (0 : Matrix (Fin 3) (Fin 3) ℝ) ∉ motions 1 := by
  intro h
  have := h.1
  simp at this

theorem gamma_positive (d N : ℕ) : (1 : Matrix (Fin (d+2)) (Fin (d+2)) ℝ) ∈ gamma d N := by
  refine ⟨motions_positive d, fun i j => ?_⟩
  by_cases h : i = j
  · exact ⟨1, by subst j; simp, by simp [h]⟩
  · exact ⟨0, by simp [h], by simp [h]⟩

/-- The spatial half turn fixes the time coordinate. -/
def turn : motions 1 := by
  refine ⟨Matrix.diagonal ![-1,-1,1], ?_, ?_, ?_⟩
  · norm_num [Matrix.det_diagonal, Fin.prod_univ_succ]
  · intro x y
    norm_num [lorentz, Fin.sum_univ_succ, Fin.last, Fin.castSucc, Matrix.mulVec_diagonal]
  · intro x
    norm_num [future, lorentz, Fin.sum_univ_succ, Fin.last, Fin.castSucc, Matrix.mulVec_diagonal]

theorem gamma_negative : turn.val ∉ gamma 1 8 := by
  intro h
  obtain ⟨z,hz,hm⟩ := h.2 0 0
  change (-1 : ℝ) = (z : ℝ) at hz
  have he : (-1 : ℤ) = z := by exact_mod_cast hz
  subst z
  revert hm
  decide

theorem orbit_positive : axis ∈ orbit 8 axis :=
  ⟨1, gamma_positive 2 8, Matrix.one_mulVec _⟩

theorem orbit_negative : sample ∉ orbit 8 axis := by
  rintro ⟨g,hg,h⟩
  obtain ⟨a,ha,ha'⟩ := hg.2 1 0
  obtain ⟨b,hb,hb'⟩ := hg.2 1 3
  have hh := congrFun h 1
  change (g.mulVec ![((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ)]) 1 =
    ((2 : ℤ) : ℝ) at hh
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hh
  rw [ha,hb] at hh
  have he : a + b = (2 : ℤ) := by exact_mod_cast hh
  have hm := congrArg (fun z : ℤ => (z : ZMod 8)) he
  change (a : ZMod 8) = 0 at ha'
  change (b : ZMod 8) = 0 at hb'
  rw [Int.cast_add, ha', hb'] at hm
  revert hm
  decide

theorem scaledCount_positive : scaledCount {axis} 1 = 1 := by
  have h : height axis ≤ 1 := by change ((1 : ℤ) : ℝ) ≤ 1; norm_num
  have he : {v ∈ ({axis} : Set (primitive 2)) | height v ≤ 1} = {axis} := by
    ext v
    exact ⟨fun hv => hv.1, fun hv => ⟨hv, (show v = axis from hv).symm ▸ h⟩⟩
  rw [scaledCount, he]
  simp

theorem scaledCount_negative : scaledCount {sample} 1 ≠ 1 := by
  have he : {v ∈ ({sample} : Set (primitive 2)) | height v ≤ 1} = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro v ⟨hv,hh⟩
    rw [show v = sample from hv, height_positive] at hh
    norm_num at hh
  rw [scaledCount, he]
  simp

theorem density_positive : density (∅ : Set (primitive 2)) = 0 := by
  apply Filter.Tendsto.limUnder_eq
  unfold scaledCount
  simp

theorem density_negative : density (∅ : Set (primitive 2)) ≠ 1 := by
  rw [density_positive]
  exact zero_ne_one

theorem spectrum_positive : 2 ∈ spectrum (legClasses 3) axis :=
  ⟨by decide, sample, allowed_positive, by decide⟩

theorem spectrum_negative : 0 ∉ spectrum all8 axis := fun h => (lt_irrefl _) h.1

theorem spectrum_empty (v : primitive 2) : spectrum none8 v = ∅ := by
  ext n
  simp [spectrum, allowed]

/-- The last spatial pole pairs to one with the first. -/
def north : primitive 2 := by
  refine ⟨![0,0,1,1], by decide, by decide, ?_⟩
  intro n hn
  have h : (n : ℤ) ∣ 1 := hn 2
  exact Nat.eq_one_of_dvd_one (by exact_mod_cast h)

theorem pairing_positive : pairing (axis : primitive 2) sample = 2 := by decide

theorem pairing_negative : pairing (axis : primitive 2) north ≠ 2 := by decide

theorem moved_positive : moved (axis : primitive 2) 0 1 1 2 1 = 2 := by decide

theorem moved_negative : moved (axis : primitive 2) 0 1 1 2 0 ≠ 1 := by decide

theorem consecutive_positive :
    consecutive (spectrum all8 axis) (Nat.count (· ∈ spectrum all8 axis) 1) = 1/2 := by
  let p := fun n => n ∈ spectrum all8 axis
  have h1 : p 1 := ⟨by decide, north, mem_univ _, by decide⟩
  have h2 : p 2 := ⟨by decide, sample, mem_univ _, by decide⟩
  have hc : Nat.count p 2 = Nat.count p 1 + 1 := by
    rw [Nat.count_succ, ite_eq_left h1]
  change (Nat.nth p (Nat.count p 1) : ℝ) / Nat.nth p (Nat.count p 1 + 1) = 1/2
  rw [← hc, Nat.nth_count h1, Nat.nth_count h2]
  norm_num

theorem consecutive_negative :
    consecutive (spectrum all8 axis) (Nat.count (· ∈ spectrum all8 axis) 1) ≠ 1 := by
  rw [consecutive_positive]
  norm_num

theorem ratios_positive : 1/2 ∈ ratios all8 :=
  ⟨axis, Nat.count (· ∈ spectrum all8 axis) 1, consecutive_positive.symm⟩

theorem ratios_negative : 1 ∉ ratios none8 := by
  rintro ⟨v,n,h⟩
  simp [spectrum_empty] at h

theorem radial_positive : 3 ∈ radial {2} 0 := by
  refine ⟨2, rfl, ?_, Or.inl rfl⟩
  norm_num [Real.sqrt_le_iff]

theorem radial_negative : 5 ∉ radial {2} (1/4) := by
  rintro ⟨n,rfl' : n ∈ ({2} : Set ℕ),_,h⟩
  have he : n = 2 := rfl'
  subst n
  norm_num [Real.sqrt_div, Real.sqrt_eq_rpow] at h

theorem profile_positive : profile {2} 0 True 0 = 0 := by
  apply Metric.infDist_zero_of_mem
  simp

theorem profile_negative : profile {2} 0 False 0 ≠ 0 := by
  have hr : radial {2} 0 = Ici 2 := by
    ext r
    norm_num [radial, show Real.sqrt 4 = 2 from (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)]
  simp only [profile, ite_false, hr]
  exact fun h => (by norm_num : ¬ (0 : ℝ) ∈ Ici 2)
    ((isClosed_Ici.mem_iff_infDist_zero nonempty_Ici).mpr h)

theorem inWindow_positive : inWindow (legClasses 3) 3 4 sample :=
  ⟨allowed_positive, height_positive.ge, by rw [height_positive]; norm_num⟩

theorem inWindow_negative : ¬ inWindow (legClasses 3) 0 2 sample := by
  intro h
  have := h.2.2
  norm_num [height_positive] at this

theorem axis_coordinates (i : Fin 3) : direction axis i = if i = 0 then 1 else 0 := by
  fin_cases i
  · exact direction_positive
  · change ((0 : ℤ) : ℝ) / height axis = 0
    simp
  · change ((0 : ℤ) : ℝ) / height axis = 0
    simp

/-- The sphere point represented by the primitive axis vector. -/
def polePoint : S₂ := ⟨direction axis, by
  rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one]
  simp [axis_coordinates]⟩

theorem poles_positive : polePoint ∈ poles :=
  ⟨0, 1, Or.inl rfl, axis_coordinates⟩

/-- The direction of the permitted height-three sample. -/
def samplePoint : S₂ := ⟨direction sample, by
  rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one]
  change ∑ i : Fin 3, direction sample i ^ 2 = (1 : ℝ)^2
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change (((1 : ℤ) : ℝ)/3 : ℝ)^2 + ((((2 : ℤ) : ℝ)/3 : ℝ)^2 +
    (((2 : ℤ) : ℝ)/3 : ℝ)^2) = 1^2
  norm_num⟩

theorem poles_negative : samplePoint ∉ poles := by
  rintro ⟨i,s,hs,h⟩
  have he := h 0
  change ((1 : ℤ) : ℝ) / ((3 : ℤ) : ℝ) = if (0 : Fin 3) = i then s else 0 at he
  rcases hs with rfl | rfl <;> split at he <;> norm_num at he

theorem nearest_positive : nearest all8 0 1 polePoint = 0 := by
  apply Metric.infEDist_zero_of_mem
  have h : height axis = 1 := by change ((1 : ℤ) : ℝ) = 1; norm_num
  exact ⟨axis, ⟨mem_univ _, h.symm ▸ zero_le_one, h.le⟩, rfl⟩

theorem nearest_empty (x : S₂) (L T : ℝ) : nearest none8 L T x = ∞ := by
  simp [nearest, inWindow, allowed]

theorem nearest_negative : nearest none8 0 1 polePoint ≠ 0 := by simp [nearest_empty]

theorem covering_positive : covering none8 0 1 = ∞ :=
  top_unique (le_iSup_of_le polePoint (nearest_empty polePoint 0 1).ge)

theorem covering_negative : covering none8 0 1 ≠ 0 := by simp [covering_positive]

theorem profile_empty (β r : ℝ) : profile ∅ β False r = 0 := by
  simp [profile, radial]

theorem model_positive : model none8 0 1 polePoint = 0 := by
  let _ : Nonempty ↥(primitive 2) := ⟨axis⟩
  simp [model, spectrum_empty, inWindow, allowed, profile_empty]

theorem model_negative : model none8 0 1 polePoint ≠ 1 := by simp [model_positive]

theorem sigma_positive : sigma 2 univ = 1 := by
  unfold sigma
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (mt Measure.measure_univ_eq_zero.mp (Measure.toSphere_ne_zero _))
    (measure_ne_top _ _)

theorem sigma_negative : sigma 2 univ ≠ 0 := by simp [sigma_positive]

/-- Relate the ball-volume formula to the surface measure used in the definition of sigma. -/
theorem kappa_eq_surface_ratio (d : ℕ) :
    kappa d = volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) /
      (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).toSphere.real univ := by
  rw [Measure.toSphere_real_apply_univ]
  simp [kappa]

theorem kappa_positive : kappa 2 = 1 / 4 := kappa_two

theorem kappa_negative : kappa 2 ≠ 3 / 4 := by
  rw [kappa_positive]
  norm_num

theorem radialVolume_positive (β s : ℝ) (hs : 0 ≤ s) : radialVolume 2 ∅ β False s = 0 := by
  have he : {r : ℝ | 0 ≤ r ∧ s < profile ∅ β False r} = ∅ := by
    ext r
    simp [profile_empty, not_lt.mpr hs]
  rw [radialVolume, he]
  simp

/-- Above the endpoint the entire ray has distance zero. Below it the
endpoint is a competitor within distance two. -/
theorem radialVolume_ray : radialVolume 2 {2} 0 False 2 = 0 := by
  have he : {r : ℝ | 0 ≤ r ∧ 2 < profile {2} 0 False r} = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro r ⟨hr,hh⟩
    apply (not_le.mpr hh)
    simp only [profile, ite_false]
    have hm (x : ℝ) (hx : 2 ≤ x) : x ∈ radial {2} 0 := by
      refine ⟨2, rfl, le_trans ?_ hx, Or.inl rfl⟩
      norm_num [Real.sqrt_le_iff]
    by_cases h : 2 ≤ r
    · rw [Metric.infDist_zero_of_mem (hm r h)]
      norm_num
    · refine le_trans (Metric.infDist_le_dist_of_mem (hm 2 le_rfl)) ?_
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h)), neg_sub]
      exact sub_le_self _ hr
  rw [radialVolume, he]
  simp

theorem radialVolume_negative : radialVolume 2 ∅ 0 False 1 ≠ 1 := by
  simp [radialVolume_positive _ _ zero_le_one]

theorem radialMoment_positive (β : ℝ) : radialMoment 2 ∅ β False 3 = 0 := by
  simp [radialMoment, profile_empty, Real.zero_rpow (by norm_num : (3 : ℝ) ≠ 0)]

theorem radialMoment_negative : radialMoment 2 ∅ 0 False 3 ≠ 1 := by simp [radialMoment_positive]

theorem kernelTerm_positive (β : ℝ) (lam : ℝ≥0∞) (v : primitive 2) (s : ℝ) (hs : 0 ≤ s) :
    kernelTerm none8 β lam v s = 0 := by
  simp [kernelTerm, allowed, spectrum_empty, radialVolume_positive β s hs]

theorem kernelTerm_negative : kernelTerm none8 0 ∞ axis 1 ≠ 1 := by
  simp [kernelTerm_positive _ _ _ _ zero_le_one]

theorem tailK_positive (β : ℝ) (lam : ℝ≥0∞) : tailK none8 β lam = 0 := by
  have hi (v : primitive 2) : (∫ s in Ici (0 : ℝ), kernelTerm none8 β lam v s) = 0 := by
    calc
      _ = ∫ _s in Ici (0 : ℝ), (0 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ici (fun s hs => kernelTerm_positive β lam v s hs)
      _ = 0 := by simp
  simp [tailK, hi]

theorem tailK_negative : tailK none8 0 0 ≠ 1 := by simp [tailK_positive]

theorem fixedK_positive : fixedK none8 0 = 0 := by simp [fixedK, tailK_positive]

theorem fixedK_negative : fixedK none8 (1/2) ≠ 1 := by simp [fixedK, tailK_positive]

theorem tail_positive : tail none8 0 1 1 = 1 := by
  simp [tail, nearest_empty, measureReal_def, sigma_positive]

theorem tail_negative : tail none8 0 1 1 ≠ 0 := by simp [tail_positive]

theorem tailSum_positive : tailSum none8 0 1 1 = 0 := by
  simp [tailSum, spectrum_empty, inWindow, allowed, radialVolume_positive, Real.sqrt_nonneg]

theorem tailSum_negative : tailSum none8 0 1 1 ≠ 1 := by simp [tailSum_positive]

/-- Identity representative in each dimension. -/
def ident (d : ℕ) : motions d := ⟨1, motions_positive d⟩

theorem cosetRel_positive : (cosetRel 1 8).r (ident 1) (ident 1) := rfl

theorem cosetRel_negative : ¬ (cosetRel 1 8).r turn (ident 1) := by
  intro h
  change (fun g => turn.val * g) '' gamma 1 8 = (fun g => (ident 1).val * g) '' gamma 1 8 at h
  have ht : turn.val ∈ (fun g => turn.val * g) '' gamma 1 8 :=
    ⟨1, gamma_positive 1 8, mul_one _⟩
  rw [h] at ht
  obtain ⟨g,hg,he⟩ := ht
  change 1 * g = turn.val at he
  rw [one_mul] at he
  exact gamma_negative (he ▸ hg)

theorem pullEvent_positive :
    Quotient.mk (cosetRel 1 8) (ident 1) ∈ pullEvent turn univ :=
  ⟨ident 1, turn, rfl, (mul_one _).symm, mem_univ _⟩

theorem pullEvent_negative :
    Quotient.mk (cosetRel 1 8) (ident 1) ∉ pullEvent turn ∅ := by
  simp [pullEvent]

theorem limitAt_positive (g : motions 2) : limitAt none8 0 g = ∞ := by
  simp [limitAt, allowed]

theorem limitAt_north : limitAt all8 0 (ident 2) = 0 := by
  apply bot_unique
  refine iInf_le_of_le north (iInf_le_of_le (mem_univ _) ?_)
  simp [ident, north, Fin.last, Fin.castSucc]

theorem limitAt_negative : limitAt all8 0 (ident 2) ≠ ∞ := by simp [limitAt_north]

theorem limitY_positive (q : Quotient (cosetRel 2 8)) : limitY none8 0 q = ∞ :=
  limitAt_positive q.out

theorem limitY_negative :
    limitY none8 0 (Quotient.mk (cosetRel 2 8) (ident 2)) ≠ 0 := by simp [limitY_positive]

theorem moment_positive : 0 ≤ moment all8 0 1 1 := by
  apply integral_nonneg
  intro x
  simp [ENNReal.toReal_nonneg]

theorem moment_negative : ¬ moment all8 0 1 1 < 0 := not_lt.mpr moment_positive

theorem weight_positive : weight none8 0 3 sample = 0 := by
  simp [weight, allowed, spectrum_empty, radialMoment_positive]

theorem weight_negative : weight none8 0 3 sample ≠ 1 := by simp [weight_positive]

theorem legClasses_positive : (fun i => (sample.val i : ZMod (2^3))) ∈ legClasses 3 :=
  allowed_positive

theorem legClasses_negative : (fun i => (axis.val i : ZMod (2^3))) ∉ legClasses 3 :=
  allowed_negative

theorem legTest_positive : legTest 3 2 0 0 := by simp [legTest]

theorem legTest_negative : ¬ legTest 3 3 4 4 := by norm_num [legTest]

theorem legTest_four : legTest 3 4 0 0 := by
  simp only [legTest]
  decide

theorem legTest_five : ¬ legTest 3 5 0 2 := by simp [legTest]

theorem catalanTerm_positive : catalanTerm 0 = 1 := by simp [catalanTerm]

theorem catalanTerm_negative : catalanTerm 1 ≠ 1 := by norm_num [catalanTerm]

theorem polarHeights_positive : 3 ∈ polarHeights 3 3 := by
  exact ⟨by decide, by norm_num, 1, 2, by decide⟩

theorem polarHeights_negative : 1 ∉ polarHeights 3 3 := by
  rintro ⟨_,_,a,b,_,_,_,h⟩
  exact h (by norm_num)

theorem logSection_positive : logSection ({axis} : Set (primitive 2)) 0 = 0 := logSection_small _ zero_lt_one

theorem logSection_negative : logSection ({axis} : Set (primitive 2)) 0 ≠ 1 := by simp [logSection_positive]

theorem frozenSum_positive : frozenSum none8 0 (height axis) 1 = 0 := by
  simp [frozenSum, spectrum_empty, allowed, radialVolume_positive, Real.sqrt_nonneg]

theorem frozenSum_negative : frozenSum none8 0 (height axis) 1 ≠ 1 := by simp [frozenSum_positive]

theorem legIndicator_positive : legIndicator 1 2 2 2 0 (axis : primitive 2) = 1 := by
  rw [legIndicator_zero]
  norm_num [axis]

theorem legIndicator_negative : legIndicator 1 2 2 2 1 (axis : primitive 2) ≠ 1 := by
  norm_num [legIndicator,axis]

theorem forward_positive : forward (d := 2) (fun i => ((north : primitive 2).val i : ℝ)) = 1 := by
  norm_num [forward, Fin.last, Fin.castSucc, north]

theorem forward_negative : forward (d := 2) (fun i => ((north : primitive 2).val i : ℝ)) ≠ 0 := by simp [forward_positive]

theorem backward_positive : backward (d := 2) (fun i => ((north : primitive 2).val i : ℝ)) = 0 := by
  norm_num [backward, Fin.last, Fin.castSucc, north]

theorem backward_negative : backward (d := 2) (fun i => ((north : primitive 2).val i : ℝ)) ≠ 1 := by simp [backward_positive]

theorem rayImage_positive : rayImage (ident 2 : motions 2) axis 0 = 1 := by
  simp [rayImage, ident, axis]

theorem rayImage_negative : rayImage (ident 2 : motions 2) axis 0 ≠ 0 := by simp [rayImage_positive]

theorem rayEvent_positive :
    Quotient.mk (cosetRel 2 8) (ident 2) ∈ rayEvent all8 univ :=
  (ray_event_mk _ _).mpr ⟨axis,mem_univ _,mem_univ _⟩

theorem rayEvent_negative :
    Quotient.mk (cosetRel 2 8) (ident 2) ∉ rayEvent none8 univ := by
  rw [ray_event_mk]
  simp [allowed]

theorem moving_positive : (fun i => ((north : primitive 2).val i : ℝ)) ∈ moving (d := 2) 0 0 2 := by
  simp [moving,forward_positive,backward_positive]

theorem moving_negative : (fun i => ((north : primitive 2).val i : ℝ)) ∉ moving (d := 2) 2 0 2 := by
  norm_num [moving,forward_positive,backward_positive]

theorem hopf_positive : hopf 1 0 3 = (axis : primitive 2).val 3 := by decide

theorem hopf_negative : hopf 1 0 3 ≠ (axis : primitive 2).val 1 := by decide

theorem chartScale_positive : chartScale (axis : primitive 2) = 2 := by norm_num [axis, chartScale]

theorem chartScale_negative : chartScale (axis : primitive 2) ≠ 1 := by simp [chartScale_positive]

theorem normShell_positive : (1 : GaussianInt) ∈ normShell ((axis : primitive 2).val 3).natAbs := by simp [axis]

theorem normShell_negative : (0 : GaussianInt) ∉ normShell ((axis : primitive 2).val 3).natAbs := by simp [axis]

end SharpDistanceProfilesRationalPointsSpheres.Sanity
