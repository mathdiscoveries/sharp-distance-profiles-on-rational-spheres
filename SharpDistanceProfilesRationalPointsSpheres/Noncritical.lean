/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Main
public import SharpDistanceProfilesRationalPointsSpheres.AllowedDensity
public import SharpDistanceProfilesRationalPointsSpheres.TotalDensity
public import SharpDistanceProfilesRationalPointsSpheres.ShearInvariance
public import SharpDistanceProfilesRationalPointsSpheres.Unrestricted
public import SharpDistanceProfilesRationalPointsSpheres.OpenBound
public import SharpDistanceProfilesRationalPointsSpheres.InvariantProbability
public import SharpDistanceProfilesRationalPointsSpheres.QuotientLaw
public import SharpDistanceProfilesRationalPointsSpheres.OrbitCounts

/-!
# Profiles, tails, noncritical moments and the binary specialization

The noncritical results use ordinary orbit counts obtained from cap probabilities.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


open scoped Topology Matrix
local notation "Ix" d:max => Fin (d + 2)
local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

/-- Assemble Parts 1, 2, 4 and the law and moment conclusions away from the critical order. -/
theorem noncritical_profiles
    (d N : ℕ) (hd : 1 ≤ d) (hN : 1 ≤ N)
    (A : Set (Ix d → ZMod N)) (hA : A.Nonempty ∧ ∃ v : primitive d, allowed A v)
    (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    -- Orbit counts, representative independence and existence of the integrals.
    (range (orbit (d := d) N)).Finite ∧
    (∀ X : ℝ, {v : primitive d | height v ≤ X}.Finite) ∧
    (∀ i ∈ range (orbit (d := d) N),
      Tendsto (scaledCount i) atTop (𝓝 (density i)) ∧ 0 < density i) ∧
    (∀ v : primitive d, (spectrum A v).Infinite ∧
      ∀ w ∈ orbit N v, (allowed A w ↔ allowed A v) ∧ spectrum A w = spectrum A v) ∧
    IsProbabilityMeasure (sigma d) ∧
    (∀ v : primitive d, ∀ β ∈ Ico (0 : ℝ) 1,
      (∀ e : Prop,
        (∀ s : ℝ, 0 ≤ s → IntegrableOn (fun r : ℝ => r ^ (d-1))
          {r | 0 ≤ r ∧ s < profile (spectrum A v) β e r}) ∧
        ∀ p : ℝ, 0 < p → IntegrableOn
          (fun r : ℝ => r ^ (d-1) * profile (spectrum A v) β e r ^ p) (Ici 0)) ∧
      ∀ lam : ℝ≥0∞, IntegrableOn (kernelTerm A β lam v) (Ici 0)) ∧
    -- Part 1. Both maxima are attained. The same C works throughout the window.
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ T in (atTop : Filter ℝ), 0 < T ∧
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
          |(covering A L T).toReal - P / Real.sqrt T| ≤ C/T) ∧
    (∀ α ∈ Icc 0 ρ, ∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, ∃ T : ℝ, X ≤ T ∧ 0 < T ∧
      ∃ x : Sphere d, c/T ≤ (nearest A (α*T) T x).toReal - model A (α*T) T x) ∧
    -- Part 2. The intermediate regime requires both t and T/t² to grow.
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ T in (atTop : Filter ℝ),
      ∀ L ∈ Icc 0 (ρ*T), ∀ t : ℝ, 1 ≤ t →
        |tail A L T t - tailSum A L T t| ≤ C / t ^ (d+1)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 1 ≤ R ∧
      ∀ T t : ℝ, R ≤ t → R * t^2 ≤ T → ∀ L ∈ Icc 0 (ρ*T),
        |t^d * tail A L T t - tailK A (L/T) (ENNReal.ofReal (L*t^2/T))| < ε) ∧
    (∃ θ : ℝ, IsLeast (ratios A) θ ∧ 0 < θ ∧ θ < 1 ∧
      (∀ α ∈ Ioc 0 θ, fixedK A α = fixedK A θ) ∧
      StrictMonoOn (fixedK A) (Ico θ 1) ∧
      Tendsto (fixedK A) (𝓝[<] 1) atTop ∧
      ∀ α ∈ Ioo (0 : ℝ) 1, fixedK A 0 < fixedK A α) ∧
    -- Part 3. Existence and the law for any invariant probability on G/Γ.
    (let invariant := fun μ : Measure (Quotient (cosetRel d N)) =>
        IsProbabilityMeasure μ ∧ ∀ (a : motions d) (E : Set (Quotient (cosetRel d N))),
          MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E
     (∃ μ, invariant μ) ∧ ∀ μ, invariant μ → ∀ α ∈ Ico (0 : ℝ) 1,
      (∀ g : motions d, limitY A α (Quotient.mk (cosetRel d N) g) = limitAt A α g) ∧
      Measurable (limitY A α) ∧ (∀ᵐ q ∂μ, limitY A α q < ∞) ∧
      (∀ᶠ T in (atTop : Filter ℝ), (∀ x : Sphere d, nearest A (α*T) T x < ∞) ∧
        Measurable (nearest A (α*T) T) ∧
        ∀ p : ℝ, 0 < p → Integrable
          (fun x => (T * (nearest A (α*T) T x).toReal) ^ p) (sigma d)) ∧
      (∀ t : ℝ, 0 ≤ t → Tendsto (fun T => tail A (α*T) T t) atTop
        (𝓝 (μ.real {q | ENNReal.ofReal t < limitY A α q}))) ∧
      (∀ p ∈ Ioo (0 : ℝ) d,
        Integrable (fun q => (limitY A α q).toReal ^ p) μ ∧
        Tendsto (moment A α p) atTop (𝓝 (∫ q, (limitY A α q).toReal ^ p ∂μ))) ∧
      ∀ p : ℝ, (d : ℝ) < p →
        let B := ∑' v, weight A α p v
        let main := fun T : ℝ => T ^ ((p - d)/2) * B
        Summable (weight A α p) ∧ 0 < B ∧
        Tendsto (fun T => moment A α p T / main T) atTop (𝓝 1) ∧
        (p < (d : ℝ) + 1 → ∃ C : ℝ,
          Tendsto (fun T => moment A α p T - main T) atTop (𝓝 C))) ∧
    -- Part 4. The same ρ applies to the binary windows, independently of d, N and A.
    (Summable catalanTerm ∧
      let G := ∑' l, catalanTerm l
      0 < G ∧ fixedK (legClasses 3) 0 = 11 / (32*G) ∧
      ∀ j : ℕ, 3 ≤ j →
        let B := legClasses j
        let q : ℝ := 2^(j-2)
        (∃ w : primitive 2, allowed B w) ∧
        (∀ v : primitive 2,
          (∃ i k : Fin 3, i ≠ k ∧ ∀ l : Fin 3, Even (v.val l.castSucc) ↔ l = i ∨ l = k) ∧
          ∀ i k : Fin 3, i ≠ k → Even (v.val i.castSucc) → Even (v.val k.castSucc) →
            ∀ e u : ℕ, 0 < u → Odd u →
              (2^e * u ∈ spectrum B v ↔
                (∃ a b : ℤ, (u : ℤ) = a^2 + b^2) ∧
                legTest j e (v.val i.castSucc) (v.val k.castSucc))) ∧
        IsLeast (ratios B) (1/2) ∧
        fixedK B 0 = (1 + 1/q - 1/(2*q^2))/(4*G) ∧
        (∀ α ∈ Ioc (0 : ℝ) (1/2), fixedK B α = 1/(2*G)) ∧
        poles.ncard = 6 ∧
        ∀ᶠ T in (atTop : Filter ℝ), ∃ H : ℕ, IsGreatest (polarHeights j T) H ∧
          ∀ L ∈ Icc 0 (ρ*T),
            covering B L T = ENNReal.ofReal (Real.sqrt (2 / (H : ℝ))) ∧
            ∀ x : Sphere 2, nearest B L T x = covering B L T ↔ x ∈ poles) := by
  have hlaw := fun (d N : ℕ) (hd : 1 ≤ d) (hN : 1 ≤ N) (A : Set (Ix d → ZMod N))
      (ha : ∃ v, allowed A v) (μ : Measure (Quotient (cosetRel d N))) (hμ : IsProbabilityMeasure μ)
      (hi : ∀ (a : motions d) (E : Set (Quotient (cosetRel d N))),
        MeasurableSet E → MeasurableSet (pullEvent a E) ∧ μ (pullEvent a E) = μ E)
      (α : ℝ) (hα : α ∈ Ico (0:ℝ) 1) (t : ℝ) (ht : 0 ≤ t) =>
    @quotient_law d N A hd hN ha μ hμ hi α hα t ht
  have hρ : ρ ∈ Ico (0:ℝ) 1 := ⟨hρ₀.le,hρ₁⟩
  have hc := fun i hi => (orbit_counts hd hN i hi).1

  have hp := fun i hi => orbit_density_pos hd hN hi (hc i hi)
  have htot (j : ℕ) : (∑' o : ↥(range (orbit (d := 2) (2^j))), density o.val) =
      3 / (2 * ∑' l, catalanTerm l) := by
    have hn : 1 ≤ 2^j := one_le_pow₀ (by decide)
    apply binary_total hn
    exact fun i hi => (orbit_counts (by decide : 1 ≤ 2) hn i hi).1

  have hshear (j : ℕ) : ∀ i k : Fin 3, i ≠ k → ∀ l r : ℕ, l ≤ j → r ≤ j → ∀ m : ℤ,
      (∑' o : ↥(range (orbit (d := 2) (2^j))),
        density o.val * legIndicator i k l r m o.property.choose) =
      (∑' o : ↥(range (orbit (d := 2) (2^j))),
        density o.val * legIndicator i k l r 0 o.property.choose) := by
    have hn : 1 ≤ 2^j := one_le_pow₀ (by decide)
    obtain ⟨μ,hμ,hi⟩ := invariant_probability 2 _ (by decide) hn
    let : IsProbabilityMeasure μ := hμ
    apply shear_invariance (fun i h => (orbit_counts (by decide : 1 ≤ 2) hn i h).1) μ hi

    intro C hC ν hν hi'
    simpa only [zero_mul] using hlaw 2 _ (by decide) hn C hC ν hν hi' 0
      ⟨le_rfl,zero_lt_one⟩ (1/4) (by norm_num)
  have hallow (j : ℕ) (hj : 3 ≤ j) := allowed_density hj (hshear j)
  simp_rw [htot] at hallow
  have ha := hA.2
  refine ⟨finite_orbits d hN,finite_section,fun i hi => ⟨hc i hi,hp i hi⟩,
    orbit_spectra hd hN ha,sigma_probability d,profile_integrals hd hN ha,
    uniform_profiles hd hN ha hρ,profile_sharpness hd hN ha hρ,
    tail_expansion hd hN ha hρ,intermediate_tail hd hN ha hc hρ,
    coefficient_transition hd hN ha hp,⟨invariant_probability d N hd hN,?_⟩,catalan_summable,catalan_pos,?_,?_⟩
  · intro μ hμ α hα
    let : IsProbabilityMeasure μ := hμ.1
    have hl := hlaw d N hd hN A ha μ hμ.1 hμ.2 α hα
    obtain ⟨hf,hs⟩ := moments_of_law hd hN ha hα μ hl
    let g := fun t : ℝ => μ.real {q | ENNReal.ofReal t < limitY A α q}
    refine ⟨limitY_mk A α,limitY_measurable A α,hf,window_moments hd hN ha hα,hl,
      hs,?_⟩
    intro p hpd
    obtain ⟨hb,hb',hr⟩ := supercritical_asymptotic hd hN ha hα hpd
    exact ⟨hb,hb',hr,fun h => additive_of_law hd hN ha hα hpd h (g := g) hl⟩
  · exact (binary_coefficients le_rfl (htot 3) (hallow 3 le_rfl)).2.2 rfl
  intro j hj
  have hb := binary_coefficients hj (htot j) (hallow j hj)
  refine ⟨binary_nonempty j hj,fun v => ⟨(leg_parity v).2,?_⟩,
    half_threshold j hj,hb.1,hb.2.1,pole_count,six_poles j hj hρ⟩
  exact fun i k hik hi hk _ _ hq ho => pairing_criterion j hj v i k hik hi hk hq ho

end SharpDistanceProfilesRationalPointsSpheres
