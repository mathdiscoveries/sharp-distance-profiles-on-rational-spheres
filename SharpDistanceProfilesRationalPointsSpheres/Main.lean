/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.SphericalLaw
public import SharpDistanceProfilesRationalPointsSpheres.Critical
public import SharpDistanceProfilesRationalPointsSpheres.CountLimit
public import SharpDistanceProfilesRationalPointsSpheres.DilationLimit
public import SharpDistanceProfilesRationalPointsSpheres.FinitePart
public import SharpDistanceProfilesRationalPointsSpheres.Descent
public import SharpDistanceProfilesRationalPointsSpheres.Windows
public import SharpDistanceProfilesRationalPointsSpheres.Covering
public import SharpDistanceProfilesRationalPointsSpheres.Plateau
public import SharpDistanceProfilesRationalPointsSpheres.Catalan
public import SharpDistanceProfilesRationalPointsSpheres.PolarDistance
public import SharpDistanceProfilesRationalPointsSpheres.BinaryRatios
public import SharpDistanceProfilesRationalPointsSpheres.LegNecessity
public import SharpDistanceProfilesRationalPointsSpheres.Weights
public import SharpDistanceProfilesRationalPointsSpheres.Subcritical
public import SharpDistanceProfilesRationalPointsSpheres.Divergence
public import SharpDistanceProfilesRationalPointsSpheres.FiniteOrbits
public import SharpDistanceProfilesRationalPointsSpheres.Dirichlet
public import SharpDistanceProfilesRationalPointsSpheres.Upper
public import SharpDistanceProfilesRationalPointsSpheres.WindowLayers
public import SharpDistanceProfilesRationalPointsSpheres.Sharpness
public import SharpDistanceProfilesRationalPointsSpheres.TailEvents
public import SharpDistanceProfilesRationalPointsSpheres.TailError
public import SharpDistanceProfilesRationalPointsSpheres.IntegratedError
public import SharpDistanceProfilesRationalPointsSpheres.Localize
public import SharpDistanceProfilesRationalPointsSpheres.BinaryConstants
public import SharpDistanceProfilesRationalPointsSpheres.TailOrbits
public import SharpDistanceProfilesRationalPointsSpheres.OrbitLower

/-!
# Uniform profile estimates and transitions of the tail coefficient

Combine the pointwise lower estimate with simultaneous nonemptiness of the
windows and attainment of each radial maximum. The exact polar distances
give a lower bound for the binary covering radius. The coefficient theorem
assumes positivity of the densities. The orbit set is finite by the
marked frame argument. Approximation within the pairing layers gives the
pointwise upper estimate and the covering formula. The strict tail
expansion also yields the leading moment asymptotic above the dimension.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}
local notation "Sphere" d:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1


/-- In all sufficiently large windows the covering radius is finite, the
model supremum exists and bounds the nearest distance from below, and each
individual profile attains its maximum on the nonnegative half-line. -/
theorem uniform_lower_profiles (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    ∀ᶠ T in (atTop : Filter ℝ), 0 < T ∧ ∀ L ∈ Icc 0 (ρ*T),
      covering A L T < ∞ ∧
      (∀ x : Sphere d, nearest A L T x < ∞ ∧
        IsLUB (range fun v : primitive d =>
          profile (spectrum A v) (L/T) (inWindow A L T v)
            (Real.sqrt (height v * T) * dist x.val (direction v)) / Real.sqrt (height v * T))
          (model A L T x) ∧
        0 ≤ (nearest A L T x).toReal - model A L T x) ∧
      ∃ peak : primitive d → ℝ, ∀ v,
        IsGreatest (profile (spectrum A v) (L/T) (inWindow A L T v) '' Ici 0) (peak v) := by
  filter_upwards [windows_nonempty hd hN ha hρ] with T h
  refine ⟨h.1, ?_⟩
  intro L hL
  have hw := h.2 L hL.2
  refine ⟨covering_finite hw, model_lower hL.1 hw, Classical.axiomOfChoice ?_⟩
  intro v
  obtain ⟨R,hR,hr⟩ := radial_ray hd hN ha v hρ
  exact profile_peak (hr (L/T) ⟨div_nonneg hL.1 h.1.le,(div_le_iff₀ h.1).mpr hL.2⟩)
    hR (inWindow A L T v)

/-- For all sufficiently large upper endpoints the distance at a pole gives
the indicated uniform lower bound throughout the binary windows. -/
theorem polar_covering_lower (j : ℕ) (hj : 3 ≤ j) {ρ : ℝ} (hρ : ρ < 1) :
    ∀ᶠ T in (atTop : Filter ℝ), ∃ H : ℕ, IsGreatest (polarHeights j T) H ∧
      ∀ L ∈ Icc 0 (ρ*T), ENNReal.ofReal (Real.sqrt (2 / (H : ℝ))) ≤
        covering (legClasses j) L T := by
  have hp : poles.Nonempty := by
    by_contra h
    have he := pole_count
    rw [Set.not_nonempty_iff_eq_empty.mp h,Set.ncard_empty] at he
    contradiction
  obtain ⟨x,hx⟩ := hp
  filter_upwards [polar_distances j hj hρ] with T h
  obtain ⟨H,hH,he⟩ := h
  refine ⟨H,hH,fun L hL => ?_⟩
  rw [← he L hL x hx]
  exact le_iSup (nearest (legClasses j) L T) x

/-- The model maximum is the height-weighted peak divided by the square
root of the upper endpoint. A common pointwise error bound transfers to
the covering radius for every sufficiently large window. -/
theorem covering_from_profiles (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    ∀ᶠ T in (atTop : Filter ℝ), ∀ L ∈ Icc 0 (ρ*T),
      ∃ (peak : primitive d → ℝ) (P : ℝ),
        (∀ v, IsGreatest (profile (spectrum A v) (L/T) (inWindow A L T v) '' Ici 0)
          (peak v)) ∧
        IsGreatest (range fun v => peak v / Real.sqrt (height v)) P ∧
        IsGreatest (range (model A L T)) (P / Real.sqrt T) ∧
        P / Real.sqrt T ≤ (covering A L T).toReal ∧
        ∀ E : ℝ, (∀ x, (nearest A L T x).toReal - model A L T x ≤ E) →
          |(covering A L T).toReal - P / Real.sqrt T| ≤ E :=
  covering_reduction hd hN ha (finite_orbits d hN) hρ

/-- The upper estimate follows from uniform approximation of bounded
scaled radial targets for centers of sufficiently small relative height. -/
theorem upper_from_layers (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1)
    (hl : ∀ F : ℝ, 0 ≤ F → ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ᶠ T in (atTop : Filter ℝ), ∀ L ∈ Icc 0 (ρ*T),
        ∀ v : primitive d, height v ≤ δ*T →
        ∀ z : Sphere d, ∀ r ∈ radial (spectrum A v) (L/T), r ≤ F →
          Real.sqrt (height v * T) * dist z.val (direction v) = r →
          ∃ w, inWindow A L T w ∧ dist z.val (direction w) ≤ C/T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in (atTop : Filter ℝ), ∀ L ∈ Icc 0 (ρ*T), ∀ x : Sphere d,
      (nearest A L T x).toReal - model A L T x ≤ C/T :=
  upper_reduction hd hN ha (finite_orbits d hN) hρ (sphere_approximation ha.choose) hl

/-- Both the pointwise and covering estimates hold with one constant
throughout all sufficiently large windows, with the radial maxima and
the maximum over centers attained. -/
theorem uniform_profiles (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in (atTop : Filter ℝ), 0 < T ∧
      ∀ L ∈ Icc 0 (ρ*T),
        covering A L T < ∞ ∧
        (∀ x : Sphere d, nearest A L T x < ∞ ∧
          IsLUB (range fun v : primitive d =>
            profile (spectrum A v) (L/T) (inWindow A L T v)
              (Real.sqrt (height v * T) * dist x.val (direction v)) / Real.sqrt (height v * T))
            (model A L T x) ∧
          0 ≤ (nearest A L T x).toReal - model A L T x ∧
          (nearest A L T x).toReal - model A L T x ≤ C/T) ∧
        ∃ (peak : primitive d → ℝ) (P : ℝ),
          (∀ v, IsGreatest (profile (spectrum A v) (L/T) (inWindow A L T v) '' Ici 0)
            (peak v)) ∧
          IsGreatest (range fun v => peak v / Real.sqrt (height v)) P ∧
          |(covering A L T).toReal - P / Real.sqrt T| ≤ C/T := by
  obtain ⟨C,hC,hu⟩ := upper_from_layers hd hN ha hρ (window_layers hd hN A hρ)
  refine ⟨C,hC,?_⟩
  filter_upwards [hu,uniform_lower_profiles hd hN ha hρ,
    covering_from_profiles hd hN ha hρ] with T h ht hc
  refine ⟨ht.1,?_⟩
  intro L hL
  obtain ⟨hf,hl,_⟩ := ht.2 L hL
  obtain ⟨peak,P,hp,hP,_,_,he⟩ := hc L hL
  refine ⟨hf,?_,peak,P,hp,hP,he _ (h L hL)⟩
  intro x
  exact ⟨(hl x).1,(hl x).2.1,(hl x).2.2,h L hL x⟩

open scoped Topology

/-- Uniform polynomial decay of the strict tail, including all nonnegative
levels and every sufficiently large height window. -/
theorem uniform_decay (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ T in (atTop : Filter ℝ), ∀ L ∈ Icc 0 (ρ*T),
      ∀ t : ℝ, 0 ≤ t → tail A L T t ≤ B / (max 1 t)^d := by
  obtain ⟨C,hC,hu⟩ := upper_from_layers hd hN ha hρ (window_layers hd hN A hρ)
  obtain ⟨r,hr,hr'⟩ := uniform_ray hd hN ha (finite_orbits d hN) hρ
  let R := r+1
  have hR : 0 < R := by unfold R; positivity
  let B : ℝ := 2 * (5^(d+1) * 2^d) * (2*R)^d * (2^(d+1)*R^d)
  let U := max 1 (2*C)
  have hU : 1 ≤ U := le_max_left _ _
  refine ⟨max (U^d) B,(one_le_pow₀ hU).trans (le_max_left _ _),?_⟩
  filter_upwards [hu, windows_nonempty hd hN ha hρ] with T hu' ht
  intro L hL t _
  have hT := ht.1
  have ht' : 0 < max 1 t := zero_lt_one.trans_le (le_max_left _ _)
  by_cases h : t ≤ U
  · let := sigma_probability d
    refine measureReal_le_one.trans ((one_le_div (by positivity)).mpr ?_)
    exact (pow_le_pow_left₀ ht'.le (max_le hU h) d).trans (le_max_left _ _)
  have h1 := hU.trans (le_of_not_ge h)
  rw [max_eq_right h1]
  have hβ : L/T ∈ Icc 0 ρ := ⟨div_nonneg hL.1 hT.le,(div_le_iff₀ hT).mpr hL.2⟩
  have hrr : ∀ v, Ici R ⊆ radial (spectrum A v) (L/T) := fun v =>
    (Ici_subset_Ici.mpr (show r ≤ R by unfold R; linarith)).trans (hr' v _ hβ)
  exact (large_tail_bound hd hR hL.1 hT (zero_lt_one.trans_le h1)
    ((le_max_right _ _).trans (le_of_not_ge h)) (ht.2 L hL.2) hrr (hu' L hL)).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg (zero_le_one.trans h1) _))

/-- For a probability on the quotient, convergence of all nonnegative
strict tails at the fixed fraction implies almost sure finiteness and
convergence of moments strictly between zero and the dimension. -/
theorem moments_of_law (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {α : ℝ} (hα : α ∈ Ico (0:ℝ) 1)
    (μ : Measure (Quotient (cosetRel d N))) [IsProbabilityMeasure μ]
    (hl : ∀ t : ℝ, 0 ≤ t → Tendsto (fun T => tail A (α*T) T t) atTop
      (𝓝 (μ.real {q | ENNReal.ofReal t < limitY A α q}))) :
    (∀ᵐ q ∂μ, limitY A α q < ∞) ∧
      ∀ p ∈ Ioo (0 : ℝ) d,
        Integrable (fun q => (limitY A α q).toReal ^ p) μ ∧
        Tendsto (moment A α p) atTop (𝓝 (∫ q, (limitY A α q).toReal ^ p ∂μ)) := by
  obtain ⟨B,_,h⟩ := uniform_decay hd hN ha hα
  have hb : ∀ᶠ T in (atTop : Filter ℝ), ∀ t : ℝ, 0 ≤ t →
      tail A (α*T) T t ≤ B / (max 1 t)^d := by
    filter_upwards [h,eventually_gt_atTop 0] with T hu hT
    exact hu _ ⟨mul_nonneg hα.1 hT.le,le_rfl⟩
  exact ⟨limit_finite_of_tails hd μ hb hl,subcritical_moments hd hN ha hα μ hb hl⟩

/-- Assuming positive density on each orbit, the least ratio marks
the end of the positive-fraction plateau. The coefficient then increases
strictly and tends to infinity. Every positive fraction below one has
larger coefficient than the cumulative window. -/
theorem coefficient_transition (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    (hc : ∀ i ∈ range (orbit (d := d) N), 0 < density i) :
    ∃ θ : ℝ, IsLeast (ratios A) θ ∧ 0 < θ ∧ θ < 1 ∧
      (∀ α ∈ Ioc 0 θ, fixedK A α = fixedK A θ) ∧
      StrictMonoOn (fixedK A) (Ico θ 1) ∧
      Tendsto (fixedK A) (𝓝[<] 1) atTop ∧
      ∀ α ∈ Ioo (0 : ℝ) 1, fixedK A 0 < fixedK A α := by
  have hf := finite_orbits d hN
  obtain ⟨θ,hθ,h0,h1⟩ := ratio_threshold hd hN ha hf
  exact ⟨θ,hθ,h0,h1,fixed_plateau hd hN ha hθ.2,fixed_strict hd hN ha hf hc hθ.1,
    fixed_diverges hd hN ha hf hc,fixed_above_zero hd hN ha hf hc⟩

/-- Uniform error for the strict tail at every level at least one.
The bound holds simultaneously over the full family of windows. -/
theorem tail_expansion (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {ρ : ℝ} (hρ : ρ ∈ Ico (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in (atTop : Filter ℝ),
      ∀ L ∈ Icc 0 (ρ*T), ∀ t : ℝ, 1 ≤ t →
        |tail A L T t - tailSum A L T t| ≤ C / t ^ (d+1) := by
  obtain ⟨R,hR,hr⟩ := uniform_ray hd hN ha (finite_orbits d hN) hρ
  obtain ⟨C,hC,h⟩ := uniform_profiles hd hN ha hρ
  obtain ⟨B,hB,hb⟩ := tail_sum_bound hd hN ha (finite_orbits d hN) hρ
  obtain ⟨D,hD,hs⟩ := tail_shift hd hN ha hρ
  let U := 2*(C+R+R^2+1)
  let V := D * (C+R^2) * 2^(d+1) + D*R^2 + ((d:ℝ)+1)*R^2*B
  have hU : 0 < U := by unfold U; positivity
  refine ⟨max ((1+B)*U^(d+1)) V,lt_of_lt_of_le (by positivity) (le_max_left _ _),?_⟩
  filter_upwards [h,windows_nonempty hd hN ha hρ,eventually_ge_atTop (R^2)] with T hu hw hT
  intro L hL t ht
  have ht0 := zero_lt_one.trans_le ht
  have hp := hu.1
  by_cases ht' : U ≤ t
  · refine le_trans (large_tail_error hd hp hT hR ht hC hB hD ht' hL.1 (hw.2 L hL.2)
      (fun v => hr v _ ⟨div_nonneg hL.1 hp.le,(div_le_iff₀ hp).mpr hL.2⟩) ?_
      (hb T hp L hL) (hs T hp L hL)) (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
    intro x
    have hx := (hu.2 L hL).2.1 x
    exact ⟨hx.1,hx.2.2⟩
  have hb' := hb T hp L hL t ht0.le
  rw [max_eq_right ht] at hb'
  have hs' := hb'.trans (div_le_self hB.le (one_le_pow₀ ht))
  let _ := sigma_probability d
  have ht1 : tail A L T t ≤ 1 := measureReal_le_one
  have ht2 : 0 ≤ tail A L T t := measureReal_nonneg
  apply (le_div_iff₀ (by positivity)).mpr
  refine le_trans (mul_le_mul ?_ (pow_le_pow_left₀ ht0.le (le_of_not_ge ht') _) (by positivity)
    (by positivity : 0 ≤ 1+B)) (le_max_left _ _)
  rw [abs_le]
  constructor <;> linarith [tail_sum_nonneg A L t hp]

/-- For every fixed fraction below one and moment order above the
dimension the series converges to a positive number. It is the leading
coefficient in the moment asymptotic. -/
theorem supercritical_asymptotic (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {α p : ℝ} (hα : α ∈ Ico (0:ℝ) 1) (hp : (d:ℝ) < p) :
    let B := ∑' v, weight A α p v
    Summable (weight A α p) ∧ 0 < B ∧
      Tendsto (fun T : ℝ => moment A α p T / (T ^ ((p-d)/2) * B)) atTop (𝓝 1) := by
  have hf := finite_orbits d hN
  obtain ⟨hs,hpos⟩ := supercritical_coefficient hd hN ha hf hα hp
  refine ⟨hs,hpos,?_⟩
  obtain ⟨R,hR,hr⟩ := uniform_ray hd hN ha hf hα
  obtain ⟨U,hU,hu⟩ := uniform_profiles hd hN ha hα
  obtain ⟨B,hB,hb⟩ := uniform_decay hd hN ha hα
  obtain ⟨D,hD,hd'⟩ := tail_sum_bound hd hN ha hf hα
  obtain ⟨C,_,he⟩ := tail_expansion hd hN ha hα
  have hB' := zero_lt_one.trans_le hB
  have herr := integrated_error hd hN ha hα hp (add_pos hB' hD)
    (by positivity : 0 < 2*R+2*U) (C := C)
  have herr' := herr (by
    filter_upwards [he,eventually_gt_atTop 0] with T h hT
    exact h _ ⟨mul_nonneg hα.1 hT.le,le_rfl⟩) (by
    filter_upwards [hb,eventually_gt_atTop 0] with T h hT
    intro t ht
    have hx : α*T ∈ Icc 0 (α*T) := ⟨mul_nonneg hα.1 hT.le,le_rfl⟩
    rw [add_div]
    exact (abs_sub _ _).trans (add_le_add
      ((abs_of_nonneg (show 0 ≤ tail A (α*T) T t from measureReal_nonneg)).le.trans
        (h _ hx _ ht.le))
      ((abs_of_nonneg (tail_sum_nonneg A (α*T) t hT)).le.trans (hd' _ hT _ hx _ ht.le)))) (by
    filter_upwards [hu,windows_nonempty hd hN ha hα,eventually_ge_atTop 1] with T h hw hT
    intro t ht
    have hl := mul_nonneg hα.1 hw.1.le
    apply common_cutoff hR hl hT hU ht (hw.2 _ le_rfl)
    · rw [mul_div_cancel_right₀ α hw.1.ne']
      exact fun v => hr v α ⟨hα.1,le_rfl⟩
    · exact fun x => ((h.2 _ ⟨hl,le_rfl⟩).2.1 x).2.2.2)
  have ht := herr'.add (truncated_limit hd hN ha hα hp)
  simp only [sub_add_cancel,zero_add] at ht
  have hl := ht.div_const (∑' v, weight A α p v)
  rw [div_self hpos.ne'] at hl
  exact hl.congr' (Eventually.of_forall fun T => by dsimp; ring)


/-- For a fixed exponent at least three, the six poles are exactly the
maximizers in all the indicated windows once the upper endpoint is large.
The same greatest admissible polar height gives all these covering radii. -/
theorem six_poles (j : ℕ) (hj : 3 ≤ j) {ρ : ℝ} (hρ : ρ ∈ Ico (0:ℝ) 1) :
    ∀ᶠ T in (atTop : Filter ℝ), ∃ H : ℕ, IsGreatest (polarHeights j T) H ∧
      ∀ L ∈ Icc 0 (ρ*T),
        covering (legClasses j) L T = ENNReal.ofReal (Real.sqrt (2 / (H : ℝ))) ∧
        ∀ x : Sphere 2, nearest (legClasses j) L T x = covering (legClasses j) L T ↔ x ∈ poles := by
  obtain ⟨C,_,hu⟩ := uniform_profiles (by decide) (show 1 ≤ 2^j by
    exact Nat.one_le_of_lt (by positivity)) (binary_nonempty j hj) hρ
  filter_upwards [hu,large_polar_heights hj hρ.2,polar_covering_lower j hj hρ.2,
    eventually_gt_atTop ((24*C)^2)] with T h ht hlow hc
  obtain ⟨H,hh,hm,ht'⟩ := ht
  obtain ⟨H',hh',hl⟩ := hlow
  have hEq := hh.unique hh'
  subst H'
  refine ⟨H,hh,?_⟩
  intro L hL
  have hT := h.1
  have hβ : L/T ∈ Ico (0:ℝ) 1 :=
    ⟨div_nonneg hL.1 hT.le,(div_lt_one hT).mpr (hL.2.trans_lt (mul_lt_of_lt_one_left hT hρ.2))⟩
  have hp := polar_minimum hh (hL.2.trans hm) ht'
  have hu' := (h.2 L hL).2.1
  have ha (x : Sphere 2) (hx : nearest (legClasses j) L T x = covering (legClasses j) L T) :
      x ∈ poles := by
    have hd : Real.sqrt (2/(H:ℝ)) ≤ (nearest (legClasses j) L T x).toReal := by
      rw [hx,← ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
      exact ENNReal.toReal_mono (h.2 L hL).1.ne (hl L hL)
    obtain ⟨_,hs,_,he⟩ := hu' x
    have hg := polar_margin (Nat.cast_pos.mpr hh.1.1) hh.1.2.1 hc
    by_contra hn
    have hb : model (legClasses j) L T x ≤ (4/3) / Real.sqrt T := by
      apply hs.2
      rintro _ ⟨v,rfl⟩
      exact le_of_not_gt (fun hv => hn (localize hj hh.1 (hL.2.trans hm) hβ x hd v hv))
    linarith
  obtain ⟨v,_⟩ := binary_nonempty j hj
  obtain ⟨x,hx⟩ := covering_attained v (legClasses j) L T
  have he := hx.symm.trans (hp x (ha x hx))
  exact ⟨he,fun y => ⟨ha y,fun hy => (hp y hy).trans he.symm⟩⟩

/-- Transfer the uniform orbit approximation to the true tail assuming
convergence of the normalized counts on each orbit. -/
theorem intermediate_tail (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    (hc : ∀ i ∈ range (orbit (d := d) N), Tendsto (scaledCount i) atTop (𝓝 (density i)))
    {ρ : ℝ} (hρ : ρ ∈ Ico (0:ℝ) 1) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 1 ≤ R ∧
      ∀ T t : ℝ, R ≤ t → R * t^2 ≤ T → ∀ L ∈ Icc 0 (ρ*T),
        |t^d * tail A L T t - tailK A (L/T) (ENNReal.ofReal (L*t^2/T))| < ε := by
  intro ε he
  obtain ⟨C,hC,h⟩ := tail_expansion hd hN ha hρ
  obtain ⟨Y,hY⟩ := eventually_atTop.1 h
  obtain ⟨B,hB,hb⟩ := orbit_approximation hd hN ha hc hρ (half_pos he)
  let R := max (max B Y) (C / (ε/2))
  have br : B ≤ R := le_max_of_le_left (le_max_left _ _)
  refine ⟨R,hB.trans br,?_⟩
  intro T t ht hT L hL
  have ht1 := hB.trans (br.trans ht)
  have ht0 := zero_lt_one.trans_le ht1
  have hy : Y ≤ T := calc
    Y ≤ R := le_max_of_le_left (le_max_right _ _)
    _ ≤ R * t^2 := le_mul_of_one_le_right (zero_le_one.trans (hB.trans br))
      (one_le_pow₀ ht1)
    _ ≤ T := hT
  have herr : |t^d * tail A L T t - t^d * tailSum A L T t| ≤ ε/2 := by
    rw [← mul_sub,abs_mul,abs_of_pos (pow_pos ht0 _)]
    refine (mul_le_mul_of_nonneg_left (hY _ hy L hL t ht1) (by positivity)).trans ?_
    rw [pow_succ,show t^d * (C/(t^d*t)) = C/t by field_simp]
    exact (div_le_iff₀ ht0).2 (by
      rw [mul_comm]
      exact (div_le_iff₀ (half_pos he)).1 ((le_max_right _ _).trans ht))
  have hsum := hb T t (br.trans ht)
    ((mul_le_mul_of_nonneg_right br (sq_nonneg _)).trans hT) L hL
  exact lt_of_le_of_lt (abs_sub_le _ _ _) ((add_lt_add_of_le_of_lt herr hsum).trans_eq
    (add_halves ε))

/-- For orders strictly between d and d+1, convergence of the strict tails
at a fixed fraction suffices for a finite additive correction. -/
theorem additive_of_law (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {α p : ℝ} (hα : α ∈ Ico (0:ℝ) 1) (hp : (d:ℝ) < p) (hp' : p < (d:ℝ)+1)
    {g : ℝ → ℝ} (hl : ∀ t : ℝ, 0 ≤ t → Tendsto (fun T => tail A (α*T) T t) atTop
      (𝓝 (g t))) :
    ∃ C : ℝ, Tendsto (fun T : ℝ => moment A α p T -
      T ^ ((p-d)/2) * ∑' v, weight A α p v) atTop (𝓝 C) := by
  obtain ⟨_,hB,hm⟩ := supercritical_asymptotic hd hN ha hα hp
  obtain ⟨C,h⟩ := dilation_limit hd hN ha hα ((Nat.cast_nonneg _).trans_lt hp) hp'
    (tail_expansion hd hN ha hα) hl
  obtain ⟨hr,he⟩ := dilation_factor hp
  exact ⟨_,finite_part hr he hB hm h⟩


/-- Assuming convergence of the strict tails, the orbit counts and the centered
logarithmically weighted counts, the critical moment has a finite constant term. -/
theorem critical_of_law (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {α : ℝ} (hα : α ∈ Ico (0:ℝ) 1)
    (hc : ∀ i ∈ range (orbit (d := d) N), Tendsto (scaledCount i) atTop (𝓝 (density i)))
    (hg : ∀ i ∈ range (orbit (d := d) N), ∃ b : ℝ, Tendsto (fun T : ℝ =>
      logSection i T - d * density i * Real.log T) atTop (𝓝 b))
    {g : ℝ → ℝ} (hl : ∀ t : ℝ, 0 ≤ t → Tendsto (fun T => tail A (α*T) T t) atTop
      (𝓝 (g t))) :
    ∃ C : ℝ, Tendsto (fun T => moment A α d T - (d * fixedK A α / 2) * Real.log T)
      atTop (𝓝 C) := by
  obtain ⟨a,ha'⟩ := critical_remainder hd hN ha hα hc (tail_expansion hd hN ha hα) hl
  obtain ⟨b,hb⟩ := logarithmic_weights hd hN ha hα hg
  exact ⟨a+b,by simpa only [sub_add_sub_cancel] using ha'.add hb⟩

end SharpDistanceProfilesRationalPointsSpheres
