/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.TranslatedBorel

/-!
# Compact averaging sets on the motion group

Use the time entry of the inverse matrix. Right multiplication by
a rotation then preserves the defining inequality directly.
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

local notation "num" N:max v:max g:max T:max => (Set.ncard (Set.ofPred fun w => w ∈ orbit N v ∧ htg g w ≤ T) : ℝ)
local notation "rad" g:max => (Subtype.val (g : G d) *ᵥ u₊ d) (last d)

open TopologicalSpace MeasureTheory.Measure
theorem time_neighborhood (hd : 1 ≤ d) {F : Set (G d)} (hf : IsCompact F) :
    ∃ V : PositiveCompacts (G d), F ⊆ V ∧
      ∀ k : G d, (∀ z, (k.val *ᵥ z) (last d) = z (last d)) →
        MeasurePreserving (fun a => a*k) ((haarMeasure V).restrict (V : Set (G d)))
          ((haarMeasure V).restrict (V : Set (G d))) := by
  let f := fun a : G d => (a⁻¹).val (last d) (last d)
  have hfc : Continuous f := (continuous_subtype_val.matrix_elem _ _).comp continuous_inv
  obtain ⟨R,hR⟩ := ((hf.insert (1:G d)).image hfc).bddAbove
  let V := {a : G d | f a ≤ R+1}
  have hv : IsCompact V := by
    have hk : IsCompact {g : G d | ∀ i j, g.val i j ∈ Icc (-(R+1)) (R+1)} :=
      (motions_closed d).isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc.matrix
    refine (hk.image continuous_inv).of_isClosed_subset
      (isClosed_le hfc continuous_const) ?_
    intro a h
    exact ⟨a⁻¹,fun i j => abs_le.mp ((motion_entries a⁻¹ i j).trans h),inv_inv a⟩
  have hi : (interior V).Nonempty := by
    refine ⟨1,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact (hfc.continuousAt.eventually (gt_mem_nhds
      ((hR (mem_image_of_mem f (mem_insert _ _))).trans_lt (lt_add_one _)))).mono
        fun _ h => h.le
  let U : PositiveCompacts (G d) := ⟨⟨V,hv⟩,hi⟩
  refine ⟨U,fun a ha => (hR (mem_image_of_mem f (mem_insert_of_mem _ ha))).trans
    (le_add_of_nonneg_right zero_le_one),?_⟩
  intro k hk
  have h : (fun a => a*k) ⁻¹' V = V := by
    ext a
    have he := hk ((k⁻¹).val *ᵥ ((a⁻¹).val *ᵥ e₀ d))
    rw [motion_action k,mul_inv_cancel,show (1:G d).val = 1 by rfl,one_mulVec,
      motion_action] at he
    simp only [mulVec_single_one,Matrix.col,transpose_apply] at he
    simp only [V,mem_preimage,mem_ofPred_eq,f,_root_.mul_inv_rev,← he]
  have := motion_unimodular hd (haarMeasure U)
  have hm : MeasurePreserving (fun a => a*k) (haarMeasure U) (haarMeasure U) :=
    ⟨measurable_mul_const _,map_mul_right_eq_self _ _⟩
  have h' := hm.restrict_preimage hv.measurableSet
  rw [h] at h'
  exact h'

end SharpDistanceProfilesRationalPointsSpheres
