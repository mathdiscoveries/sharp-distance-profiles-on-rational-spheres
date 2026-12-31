/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Translated

/-!
# Disjoint cap counts after translation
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
local notation "htg" g:max v:max => rayImage g v (last d)
local notation "dirg" g:max v:max => (WithLp.toLp 2 (fun i : Fin (d+1) => rayImage g v (Fin.castSucc i) / htg g v) : Space d)
local notation "cnt" N:max v:max g:max T:max => ((Set.ncard (Set.ofPred fun w => w ∈ orbit N v ∧ htg g w ≤ T) : ℝ) / T^d)

theorem translated_cap_count (g₀ : G d) (N : ℕ) (u : primitive d) {T t : ℝ} (hT : 0 < T) (hsmall : t ≤ 1/4) :
    (sigma d).real {x | ∃ v ∈ orbit N u, htg g₀ v ≤ T ∧
      dist x.val (dirg g₀ v) ≤ t/T} =
    cnt N u g₀ T * (T^d * (sigma d).real {x | dist x.val (direction u) ≤ t/T}) := by
  let := sigma_probability d
  let E (v : primitive d) := {x : Sphere d | dist x.val (dirg g₀ v) ≤ t/T}
  let S := {v ∈ orbit N u | htg g₀ v ≤ T}
  have hf : S.Finite := (translated_finite g₀ T).subset fun _ h => h.2
  have he : {x : Sphere d | ∃ v ∈ orbit N u, htg g₀ v ≤ T ∧ dist x.val (dirg g₀ v) ≤ t/T} =
      ⋃ v ∈ hf.toFinset, E v := by
    ext x
    simp [S,E,and_assoc]
  rw [he,← mul_assoc,div_mul_cancel₀ _ (by positivity),
    Set.ncard_eq_toFinset_card _ hf,← nsmul_eq_mul,← Finset.sum_const]
  refine Eq.trans ?_ (Finset.sum_congr (s₁ := hf.toFinset) (f := fun v => (sigma d).real (E v))
    rfl fun v _ => equal_sphere_caps ⟨_,translated_sphere g₀ v⟩ ⟨_,direction_sphere u⟩ _)
  apply measureReal_biUnion_finset
  · intro v hv w hw hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hh := translated_spacing g₀ (hf.mem_toFinset.mp hv).2 (hf.mem_toFinset.mp hw).2 hne
    have h₁ := (le_div_iff₀ hT).mp (show dist x.val (dirg g₀ v) ≤ _ from hx)
    have h₂ := (le_div_iff₀ hT).mp (show dist x.val (dirg g₀ w) ≤ _ from hy)
    have h₃ := mul_le_mul_of_nonneg_left
      (dist_triangle_left (dirg g₀ v) (dirg g₀ w) x.val) hT.le
    linarith
  · exact fun _ _ => measurableSet_le
      (continuous_subtype_val.dist continuous_const).measurable measurable_const
  · exact fun _ _ => measure_ne_top _ _

theorem translated_cap_hit (g₀ : G d) (N : ℕ) (v : primitive d) {T t : ℝ} (hT : 0 < T) (ht : 0 ≤ t)
    (x : Sphere d) (g : G d)
    (he : ∀ w : primitive d, let y := rayImage g w
          forward y + backward y / T^2 = htg g₀ w / T ∧
          4 * backward y = T * htg g₀ w * dist x.val (dirg g₀ w)^2) :
    (∃ w ∈ orbit N v, rayImage ((π₀ d N) g).out w ∈ moving 0 t T) ↔
      ∃ w ∈ orbit N v, htg g₀ w ≤ T ∧ dist x.val (dirg g₀ w) ≤ t/T := by
  rw [orbit_hit]
  apply exists_congr
  intro w
  simp only [moving,mem_ofPred_eq,(he w).1,(he w).2,le_div_iff₀ hT,div_le_iff₀ hT,one_mul,
    zero_mul,and_iff_right ((ray_future g₀ w).1).le]
  have e : T * htg g₀ w * dist x.val (dirg g₀ w)^2 * T =
      (T * dist x.val (dirg g₀ w))^2 * htg g₀ w := by ring
  rw [← mul_div_assoc,le_div_iff₀ hT,e,mul_le_mul_iff_left₀ ((ray_future g₀ w).1),
    sq_le_sq₀ (mul_nonneg hT.le dist_nonneg) ht,mul_comm T]

end SharpDistanceProfilesRationalPointsSpheres
