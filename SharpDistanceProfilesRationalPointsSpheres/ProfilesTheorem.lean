/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Reduction
public import SharpDistanceProfilesRationalPointsSpheres.OrbitLogarithm

/-! The joint distance profile theorem, including the finite critical remainder. -/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres

open Filter Topology MeasureTheory Set
open scoped Classical ENNReal

local notation "Ix" d:max => Fin (d + 2)
local notation "Mat" d:max => Matrix (Ix d) (Ix d) ℝ
local notation "Space" d:max => EuclideanSpace ℝ (Fin (d + 1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

/-- Sharp distance profiles for rational points on spheres in congruence and height windows.
For positive dimension and level and permission meeting the primitive cone, this gives
the orbit counts, uniform profile and covering estimates, sharpness at fixed fractions,
both tail regimes and the threshold law. It also gives the quotient law and moment
asymptotics for every fixed fraction below one. The final clause gives the occurrence
criterion, constants and eventual polar maximizers in dimension two at levels 2^j, j ≥ 3. -/
theorem sharp_distance_profiles_rational_spheres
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
      (∃ C : ℝ, Tendsto (fun T => moment A α d T - (d * fixedK A α / 2) * Real.log T)
        atTop (𝓝 C)) ∧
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
  exact profiles_of_counts_and_law d N hd hN A hA ρ hρ₀ hρ₁ (orbit_logarithm hd hN)

end SharpDistanceProfilesRationalPointsSpheres
