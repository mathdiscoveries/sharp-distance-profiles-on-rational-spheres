/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Nth
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Sharp distance profiles on rational spheres

The spatial coordinates come first, followed by time. Orbits are sets of primitive
vectors. Points of the homogeneous space are matrices modulo equality of left
cosets, with the quotient measurable structure. Distances with possibly empty
competitor sets take values in the extended nonnegative reals.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres

open Filter Topology MeasureTheory Set
open scoped Classical ENNReal

local notation "Ix" d:max => Fin (d + 2)
local notation "Mat" d:max => Matrix (Ix d) (Ix d) ℝ
local notation "Space" d:max => EuclideanSpace ℝ (Fin (d + 1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

variable {d N : ℕ}

/-- The Lorentz form, with positive sign on the last coordinate. -/
def lorentz (d : ℕ) (x y : Ix d → ℝ) : ℝ :=
  x (Fin.last (d+1)) * y (Fin.last (d+1)) -
    ∑ i : Fin (d+1), x i.castSucc * y i.castSucc

/-- The future null cone with its vertex removed. -/
def future (d : ℕ) (x : Ix d → ℝ) : Prop :=
  0 < x (Fin.last (d+1)) ∧ lorentz d x x = 0

/-- Primitive integral future null vectors. The only common natural divisor is one. -/
def primitive (d : ℕ) : Set (Ix d → ℤ) :=
  {v | 0 < v (Fin.last (d+1)) ∧
    v (Fin.last (d+1)) ^ 2 = ∑ i : Fin (d+1), v i.castSucc ^ 2 ∧
    ∀ n : ℕ, (∀ i, (n : ℤ) ∣ v i) → n = 1}

/-- Height as a real number for use in windows and rescalings. -/
def height (v : primitive d) : ℝ := v.val (Fin.last (d+1))

/-- Direction of a primitive vector in the ambient Euclidean space. -/
def direction (v : primitive d) : Space d :=
  WithLp.toLp 2 (fun i : Fin (d+1) => (v.val i.castSucc : ℝ) / height v)

/-- Permission checks the ordered signed entries, including the height. -/
def allowed (A : Set (Ix d → ZMod N)) (v : primitive d) : Prop :=
  (fun i => (v.val i : ZMod N)) ∈ A

/-- The determinant-one real group preserving the form and the future cone. -/
def motions (d : ℕ) : Set (Mat d) :=
  {g | g.det = 1 ∧
    (∀ x y, lorentz d (g.mulVec x) (g.mulVec y) = lorentz d x y) ∧
    ∀ x, future d (g.mulVec x) ↔ future d x}

/-- Integral motions congruent to the identity entry by entry. -/
def gamma (d N : ℕ) : Set (Mat d) :=
  {g | g ∈ motions d ∧ ∀ i j, ∃ z : ℤ,
    g i j = (z : ℝ) ∧ (z : ZMod N) = if i = j then 1 else 0}

/-- Orbit of a center at level N. Equal sets index just one summand. -/
def orbit (N : ℕ) (v : primitive d) : Set (primitive d) :=
  {w | ∃ g ∈ gamma d N, g.mulVec (fun i => (v.val i : ℝ)) = fun i => (w.val i : ℝ)}

/-- Normalized count through a real height cutoff. -/
def scaledCount (i : Set (primitive d)) (X : ℝ) : ℝ :=
  ({v ∈ i | height v ≤ X}.ncard : ℝ) / X ^ d

/-- The limiting density, used on orbits where convergence is asserted. -/
def density (i : Set (primitive d)) : ℝ := limUnder atTop (scaledCount i)

/-- Positive integral pairings with allowed vectors of arbitrary height. -/
def spectrum (A : Set (Ix d → ZMod N)) (v : primitive d) : Set ℕ :=
  {n | 0 < n ∧ ∃ w : primitive d, allowed A w ∧
    v.val (Fin.last (d+1)) * w.val (Fin.last (d+1)) -
      (∑ i : Fin (d+1), v.val i.castSucc * w.val i.castSucc) = (n : ℤ)}

/-- Consecutive ratios of distinct positive pairings, with enumeration starting at zero. -/
def ratios (A : Set (Ix d → ZMod N)) : Set ℝ :=
  {x | ∃ (v : primitive d) (n : ℕ),
    x = (Nat.nth (· ∈ spectrum A v) n : ℝ) / Nat.nth (· ∈ spectrum A v) (n+1)}

/-- Union of the pairing intervals, with a ray for each pairing at fraction zero.
The union of these rays starts at the least endpoint for a nonempty spectrum. -/
def radial (B : Set ℕ) (β : ℝ) : Set ℝ :=
  {r | ∃ n ∈ B, Real.sqrt (2 * n) ≤ r ∧ (β = 0 ∨ r ≤ Real.sqrt (2 * n) / Real.sqrt β)}

/-- Distance to the radial set after adjoining the center exactly when e holds. -/
def profile (B : Set ℕ) (β : ℝ) (e : Prop) (r : ℝ) : ℝ :=
  Metric.infDist r (if e then insert 0 (radial B β) else radial B β)

/-- The center itself is available precisely when allowed and inside the closed window. -/
def inWindow (A : Set (Ix d → ZMod N)) (L T : ℝ) (v : primitive d) : Prop :=
  allowed A v ∧ L ≤ height v ∧ height v ≤ T

/-- Nearest allowed direction in chord distance, including infinity for the empty window. -/
def nearest (A : Set (Ix d → ZMod N)) (L T : ℝ) (x : Sphere d) : ℝ≥0∞ :=
  Metric.infEDist x.val (direction '' {w | inWindow A L T w})

/-- Supremum of nearest distances over the entire sphere. -/
def covering (A : Set (Ix d → ZMod N)) (L T : ℝ) : ℝ≥0∞ :=
  ⨆ x : Sphere d, nearest A L T x

/-- Pointwise profile supremum over all centers, including those outside the window. -/
def model (A : Set (Ix d → ZMod N)) (L T : ℝ) (x : Sphere d) : ℝ :=
  ⨆ v : primitive d, profile (spectrum A v) (L/T) (inWindow A L T v)
    (Real.sqrt (height v * T) * dist x.val (direction v)) / Real.sqrt (height v * T)

/-- Surface probability obtained by normalizing Euclidean polar surface measure. -/
def sigma (d : ℕ) : Measure (Sphere d) :=
  let area := (volume : Measure (Space d)).toSphere
  (area univ)⁻¹ • area

/-- Unit d-ball volume divided by the area of the unit d-sphere.
The area is (d + 1) times the unit (d + 1)-ball volume. -/
def kappa (d : ℕ) : ℝ :=
  volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) /
    (((d : ℝ) + 1) * volume.real (Metric.ball (0 : Space d) 1))

/-- Weighted volume of a strict radial superlevel set. -/
def radialVolume (d : ℕ) (B : Set ℕ) (β : ℝ) (e : Prop) (s : ℝ) : ℝ :=
  d * kappa d * ∫ r in {r : ℝ | 0 ≤ r ∧ s < profile B β e r}, r ^ (d-1)

/-- Weighted radial moment of order p. -/
def radialMoment (d : ℕ) (B : Set ℕ) (β : ℝ) (e : Prop) (p : ℝ) : ℝ :=
  d * kappa d * ∫ r in Ici (0 : ℝ), r ^ (d-1) * profile B β e r ^ p

/-- The integrand for an orbit representative at scaled lower cutoff λ. -/
def kernelTerm (A : Set (Ix d → ZMod N)) (β : ℝ) (lam : ℝ≥0∞) (v : primitive d)
    (s : ℝ) : ℝ :=
  s ^ (d-1) * radialVolume d (spectrum A v) β
    (allowed A v ∧ lam ≤ ENNReal.ofReal (s^2)) s

/-- Two-parameter tail coefficient with one density-weighted integral per orbit. -/
def tailK (A : Set (Ix d → ZMod N)) (β : ℝ) (lam : ℝ≥0∞) : ℝ :=
  2 * (d : ℝ) * ∑' i : ↥(range (orbit (d := d) N)),
    density i.val * ∫ s in Ici (0 : ℝ), kernelTerm A β lam i.property.choose s

/-- At fixed fraction zero retain allowed centers. At positive fractions omit them. -/
def fixedK (A : Set (Ix d → ZMod N)) (α : ℝ) : ℝ :=
  tailK A α (if α = 0 then 0 else ∞)

/-- Strict tail probability on the sphere at level t for the scaled distance. -/
def tail (A : Set (Ix d → ZMod N)) (L T t : ℝ) : ℝ :=
  (sigma d).real {x | ENNReal.ofReal t < ENNReal.ofReal T * nearest A L T x}

/-- The finite-height profile sum, including all centers of height at most T. -/
def tailSum (A : Set (Ix d → ZMod N)) (L T t : ℝ) : ℝ :=
  ∑' v : {v : primitive d // height v ≤ T},
    (height v.val * T) ^ (-(d : ℝ) / 2) *
      radialVolume d (spectrum A v.val) (L/T) (inWindow A L T v.val)
        (t * Real.sqrt (height v.val / T))

/-- Matrices represent the same quotient point when their left cosets agree. -/
def cosetRel (d N : ℕ) : Setoid ↥(motions d) :=
  Setoid.ker (fun g : motions d => (fun h => g.val * h) '' gamma d N)

/-- Inverse image of an event under left multiplication on the quotient. -/
def pullEvent (a : motions d) (E : Set (Quotient (cosetRel d N))) :
    Set (Quotient (cosetRel d N)) :=
  {q | ∃ g h : motions d, Quotient.mk (cosetRel d N) g = q ∧
    h.val = a.val * g.val ∧ Quotient.mk (cosetRel d N) h ∈ E}

/-- Limiting variable at a representative, with U positive and both cutoff endpoints included. -/
def limitAt (A : Set (Ix d → ZMod N)) (α : ℝ) (g : motions d) : ℝ≥0∞ :=
  ⨅ w : primitive d, ⨅ _ : allowed A w,
    let y := g.val.mulVec (fun i => (w.val i : ℝ))
    let k := y (Fin.last (d+1))
    let z := y (Fin.last d).castSucc
    let U := (k+z)/2
    let W := (k-z)/2
    ⨅ _ : 0 < U ∧ α ≤ U ∧ U ≤ 1, ENNReal.ofReal (2 * Real.sqrt (W/U))

/-- Quotient variable evaluated at a chosen representative. The theorem requires
agreement with the representative formula for every representative. -/
def limitY (A : Set (Ix d → ZMod N)) (α : ℝ) (q : Quotient (cosetRel d N)) : ℝ≥0∞ :=
  limitAt A α q.out

/-- Moment of the scaled nearest distance, used for eventually nonempty fixed-fraction windows. -/
def moment (A : Set (Ix d → ZMod N)) (α p T : ℝ) : ℝ :=
  ∫ x, (T * (nearest A (α*T) T x).toReal) ^ p ∂sigma d

/-- Contribution of one center to the supercritical leading coefficient. -/
def weight (A : Set (Ix d → ZMod N)) (α p : ℝ) (v : primitive d) : ℝ :=
  height v ^ (-((d : ℝ) + p)/2) *
    radialMoment d (spectrum A v) α (allowed A v ∧ α = 0) p

/-- In dimension two omit exactly those residue vectors with a zero spatial coordinate. -/
def legClasses (j : ℕ) : Set (Fin 4 → ZMod (2^j)) :=
  {a | ∀ i : Fin 3, a i.castSucc ≠ 0}

/-- The four exponent ranges in the occurrence criterion, using residues of the even legs. -/
def legTest (j e : ℕ) (a b : ZMod (2^j)) : Prop :=
  let m : ZMod (2^j) := 2^(j-1)
  if e ≤ 2*j-4 then True
  else if e = 2*j-3 then ¬ ((a = 0 ∧ b = 0) ∨ (a = m ∧ b = m))
  else if e = 2*j-2 then a ≠ m ∧ b ≠ m
  else a ≠ 0 ∧ b ≠ 0

/-- Summands of Catalan's constant. -/
def catalanTerm (l : ℕ) : ℝ := (-1 : ℝ)^l / (2 * (l : ℝ) + 1)^2

/-- Signed coordinate unit directions on the two-sphere. -/
def poles : Set (Sphere 2) :=
  {x | ∃ i : Fin 3, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ k : Fin 3, x.val k = if k = i then s else 0}

/-- Candidate positive heights in the two-square formula for the polar distance. -/
def polarHeights (j : ℕ) (T : ℝ) : Set ℕ :=
  {k | 0 < k ∧ (k : ℝ) ≤ T ∧ ∃ a b : ℤ, 2 * (k : ℤ) - 1 = a^2 + b^2 ∧
    ¬ (2 : ℤ)^j ∣ a ∧ ¬ (2 : ℤ)^j ∣ b ∧ ¬ (2 : ℤ)^j ∣ (k : ℤ) - 1}

end SharpDistanceProfilesRationalPointsSpheres
