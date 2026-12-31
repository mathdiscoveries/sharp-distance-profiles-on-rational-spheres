/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.OrbitHit

/-!
# Disjoint caps within a single orbit

At level one quarter the moving hit event counts its centers without
multiplicity. The area of each cap is independent of the center.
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
local notation "G" d:max => (motions d)
local notation "e₀" d:max => (Pi.single (last d) 1 : Ix d → ℝ)

local notation "Q" d:max N:max => Quotient (cosetRel d N)
local notation "π₀" d:max N:max => Quotient.mk (cosetRel d N)

local notation "trn" i:max => Fin.castSucc (Fin.castSucc i)
local notation "Vec" d:max => (Ix d → ℝ)
local notation "u₊" d:max => ((e₀ d) + Pi.single (axis d) 1 : Vec d)
local notation "u₋" d:max => ((e₀ d) - Pi.single (axis d) 1 : Vec d)

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

theorem orbit_cap_count (N : ℕ) (u : primitive d) {T t : ℝ} (hT : 0 < T) (hsmall : t ≤ 1/4) :
    (sigma d).real {x | ∃ v ∈ orbit N u, height v ≤ T ∧
      dist x.val (direction v) ≤ t/T} =
    scaledCount (orbit N u) T * (T^d * (sigma d).real {x | dist x.val (direction u) ≤ t/T}) := by
  let := sigma_probability d
  let E (v : primitive d) := {x : Sphere d | dist x.val (direction v) ≤ t/T}
  let S := {v ∈ orbit N u | height v ≤ T}
  have hf : S.Finite := (finite_section T).subset fun _ h => h.2
  have he : {x : Sphere d | ∃ v ∈ orbit N u, height v ≤ T ∧ dist x.val (direction v) ≤ t/T} =
      ⋃ v ∈ hf.toFinset, E v := by
    ext x
    simp [S,E,and_assoc]
  rw [he,scaledCount,← mul_assoc,div_mul_cancel₀ _ (by positivity),
    Set.ncard_eq_toFinset_card _ hf,← nsmul_eq_mul,← Finset.sum_const]
  refine Eq.trans ?_ (Finset.sum_congr (s₁ := hf.toFinset) (f := fun v => (sigma d).real (E v))
    rfl fun v _ => equal_caps v u _)
  apply measureReal_biUnion_finset
  · intro v hv w hw hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hh := direction_spacing (hf.mem_toFinset.mp hv).2 (hf.mem_toFinset.mp hw).2 hne
    have h₁ := (le_div_iff₀ hT).mp (show dist x.val (direction v) ≤ _ from hx)
    have h₂ := (le_div_iff₀ hT).mp (show dist x.val (direction w) ≤ _ from hy)
    have h₃ := mul_le_mul_of_nonneg_left
      (dist_triangle_left (direction v) (direction w) x.val) hT.le
    linarith
  · exact fun _ _ => measurableSet_le
      (continuous_subtype_val.dist continuous_const).measurable measurable_const
  · exact fun _ _ => measure_ne_top _ _

theorem orbit_cap_hit (N : ℕ) (v : primitive d) {T t : ℝ} (hT : 0 < T) (ht : 0 ≤ t)
    (x : Sphere d) (g : G d)
    (he : ∀ w : primitive d, let y := rayImage g w
          forward y + backward y / T^2 = height w / T ∧
          4 * backward y = T * height w * dist x.val (direction w)^2) :
    (∃ w ∈ orbit N v, rayImage ((π₀ d N) g).out w ∈ moving 0 t T) ↔
      ∃ w ∈ orbit N v, height w ≤ T ∧ dist x.val (direction w) ≤ t/T := by
  rw [orbit_hit]
  apply exists_congr
  intro w
  simp only [moving,mem_ofPred_eq,(he w).1,(he w).2,le_div_iff₀ hT,div_le_iff₀ hT,one_mul,
    zero_mul,and_iff_right (ht_pos w).le]
  have e : T * height w * dist x.val (direction w)^2 * T =
      (T * dist x.val (direction w))^2 * height w := by ring
  rw [← mul_div_assoc,le_div_iff₀ hT,e,mul_le_mul_iff_left₀ (ht_pos w),
    sq_le_sq₀ (mul_nonneg hT.le dist_nonneg) ht,mul_comm T]

end SharpDistanceProfilesRationalPointsSpheres
