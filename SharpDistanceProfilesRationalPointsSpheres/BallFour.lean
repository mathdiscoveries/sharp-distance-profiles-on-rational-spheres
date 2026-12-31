/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Hopf
public import Mathlib.Analysis.BoxIntegral.UnitPartition
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Counting the integral points of a four-dimensional ball

Use the real-parameter volume theorem for the coordinate lattice. The
radius is the square root of the cutoff on the sum of Gaussian norms.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology
local notation "GZ" => GaussianInt

open scoped Pointwise
open Metric
local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "L₄" => Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 4)))


theorem ball_four_count :
    Tendsto (fun T : ℝ =>
      (Nat.card ↥{x : Fin 4 → ℤ | ∑ i, (x i : ℝ)^2 ≤ T} : ℝ) / T^2)
      atTop (𝓝 (Real.pi^2/2)) := by
  let incl := (EuclideanSpace.equiv (Fin 4) ℝ).symm
  let B := closedBall (0 : E) 1
  let s := incl ⁻¹' B
  have hs : IsCompact s := incl.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  have hm : volume (frontier s) = 0 := by
    rw [show frontier s = incl ⁻¹' frontier B from
      (incl.toHomeomorph.preimage_frontier _).symm,
      show volume (incl ⁻¹' frontier B) = volume (frontier B) from
        (PiLp.volume_preserving_toLp (Fin 4)).measure_preimage measurableSet_frontier.nullMeasurableSet]
    rw [show frontier B = sphere (0 : E) 1 from frontier_closedBall _ one_ne_zero,
      Measure.addHaar_sphere]
  have hv : volume.real s = Real.pi^2/2 := by
    rw [measureReal_def, show volume s = volume B from
      (PiLp.volume_preserving_toLp (Fin 4)).measure_preimage
        measurableSet_closedBall.nullMeasurableSet,
      InnerProductSpace.volume_closedBall_of_dim_even (k := 2) (by simp)]
    norm_num [Nat.factorial,ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi^2/2)]
  have hmono : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → x • s ⊆ y • s := by
    rintro x y hx hxy _ ⟨z,hz,rfl⟩
    have hy := hx.trans_le hxy
    refine ⟨(x/y) • z,?_,by dsimp only; rw [smul_smul,mul_div_cancel₀ _ hy.ne']⟩
    change incl _ ∈ closedBall (0 : E) 1
    change incl z ∈ closedBall (0 : E) 1 at hz
    rw [mem_closedBall,dist_zero_right,map_smul,norm_smul,Real.norm_of_nonneg
      (div_nonneg hx.le hy.le)]
    rw [mem_closedBall,dist_zero_right] at hz
    exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hy).mpr hxy)).trans hz
  have h := tendsto_card_div_pow_atTop_volume' s hs.isBounded hs.measurableSet hm hmono
  rw [hv] at h
  apply (h.comp Real.tendsto_sqrt_atTop).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  let t := Real.sqrt T
  have ht : 0 < t := Real.sqrt_pos.mpr hT
  have ht' : t^2 = T := Real.sq_sqrt hT.le
  let f (x : Fin 4 → ℤ) := t⁻¹ • (fun i => (x i : ℝ))
  have he (x : Fin 4 → ℤ) : f x ∈ s ↔ ∑ i, (x i : ℝ)^2 ≤ T := by
    change incl (t⁻¹ • (fun i => (x i : ℝ))) ∈ closedBall (0:E) 1 ↔ _
    rw [mem_closedBall,dist_zero_right,map_smul,norm_smul,Real.norm_of_nonneg
      (inv_pos.mpr ht).le,inv_mul_le_iff₀ ht,mul_one,← sq_le_sq₀ (norm_nonneg _) ht.le,
      ht',EuclideanSpace.real_norm_sq_eq]
    rfl
  have hc : Nat.card ↥{x : Fin 4 → ℤ | ∑ i, (x i : ℝ)^2 ≤ T} =
      Nat.card ↥(s ∩ t⁻¹ • L₄) := by
    apply Nat.card_congr
    refine Equiv.ofBijective (fun x => ⟨f x.val,(he x.val).mpr x.property,⟨(fun i => (x.val i : ℝ)),?_,rfl⟩⟩) ⟨?_,?_⟩
    · rw [SetLike.mem_coe,Module.Basis.mem_span_iff_repr_mem]
      intro i
      exact ⟨x.val i,by simp⟩
    · intro x y hxy
      have eq : f x.val = f y.val := congrArg Subtype.val hxy
      have e := smul_right_injective _ (inv_ne_zero ht.ne') eq
      exact Subtype.ext (funext fun i => Int.cast_injective (congrFun e i))
    · rintro ⟨_,hz,z,hm,rfl⟩
      rw [SetLike.mem_coe,Module.Basis.mem_span_iff_repr_mem] at hm
      simp only [Pi.basisFun_repr] at hm
      choose x hx using hm
      have e : (fun i => (x i : ℝ)) = z := funext hx
      refine ⟨⟨x,(he x).mp (by unfold f; rw [e]; exact hz)⟩,Subtype.ext ?_⟩
      change f x = _
      unfold f
      rw [e]
  change (Nat.card ↥(s ∩ t⁻¹ • L₄) : ℝ) / t^Fintype.card (Fin 4) = _
  rw [Fintype.card_fin,show t^4 = T^2 by rw [← ht']; ring,hc]

end SharpDistanceProfilesRationalPointsSpheres
