/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.TranslatedLimit
public import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-!
# Counts as Borel functions of the height and the coset

Changing a representative reindexes the orbit. A measurable section
then gives joint measurability without conditions on the quotient's
default choice of representative.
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


theorem measurable_section (d N : ℕ) :
    ∃ f : Q d N → G d, Measurable f ∧ ∀ q, (π₀ d N) (f q) = q := by
  obtain ⟨F,hF,hi,hc⟩ := representatives d N
  choose f hf he using fun q => (show q ∈ (π₀ d N) '' F from hc.symm ▸ mem_univ _)
  refine ⟨f,?_,he⟩
  let : PolishSpace (Mat d) := inferInstanceAs (PolishSpace (Ix d → Ix d → ℝ))
  have : PolishSpace (G d) := (motions_closed d).polishSpace
  intro E hE
  have h : f ⁻¹' E = (π₀ d N) '' (F ∩ E) := by
    ext q
    refine ⟨fun h => ⟨_,⟨hf q,h⟩,he q⟩,?_⟩
    rintro ⟨g,⟨hg,he'⟩,rfl⟩
    exact (show f ((π₀ d N) g) ∈ E from (hi (hf _) hg (he _)).symm ▸ he')
  rw [h]
  exact (hF.inter hE).image_of_continuousOn_injOn (coset_map d N).continuous.continuousOn
    (hi.mono inter_subset_left)

theorem translated_congr {g h : G d} (he : (π₀ d N) g = (π₀ d N) h)
    (v : primitive d) (T : ℝ) :
    {w ∈ orbit N v | htg g w ≤ T}.ncard = {w ∈ orbit N v | htg h w ≤ T}.ncard := by
  suffices H : ∀ a b : G d, (π₀ d N) a = (π₀ d N) b →
      {w ∈ orbit N v | htg b w ≤ T}.ncard ≤ {w ∈ orbit N v | htg a w ≤ T}.ncard from
    le_antisymm (H h g he.symm) (H g h he)
  intro a b e
  obtain ⟨c,hc,hc'⟩ := coset_factor e
  choose f hf _ using gamma_image hc
  apply ncard_le_ncard_of_injOn f _ _ ((translated_finite a T).subset (fun _ h => h.2))
  · rintro w ⟨hw,ht⟩
    refine ⟨orbit_subset hw ⟨c,hc,hf w⟩,?_⟩
    unfold rayImage at *
    rwa [← hc',← mulVec_mulVec,hf] at ht
  intro x _ y _ h
  by_contra hh
  have e' := hc.1.2.1 (fun i => (x.val i : ℝ)) (fun i => (y.val i : ℝ))
  rw [hf,hf,h, pairing_cast,pairing_cast] at e'
  have ez := (f y).property.2.1
  have hz : pairing (f y) (f y) = 0 := by
    simp only [pairing,← sq,ez,sub_self]
  rw [hz,Int.cast_zero] at e'
  exact (ne_of_gt (positive_pairing hh)) (by exact_mod_cast e'.symm)

theorem translated_count_measurable (N : ℕ) (v : primitive d) :
    Measurable (fun p : ℝ × Q d N =>
      {w ∈ orbit N v | htg p.2.out w ≤ p.1}.ncard) := by
  obtain ⟨f,hf,he⟩ := measurable_section d N
  simp_rw [show ∀ q : Q d N, ∀ T, {w ∈ orbit N v | htg q.out w ≤ T}.ncard =
      {w ∈ orbit N v | htg (f q) w ≤ T}.ncard from fun q T =>
    translated_congr ((Quotient.out_eq q).trans (he q).symm) v T]
  apply measurable_ncard.comp
  apply Measurable.of_mem
  intro w
  apply measurable_to_prop
  by_cases h : w ∈ orbit N v
  · simp only [preimage_singleton_true,mem_ofPred_eq,h,true_and]
    exact measurableSet_le ((ray_continuous w _).measurable.comp
      (hf.comp measurable_snd)) measurable_fst
  simp [h]

end SharpDistanceProfilesRationalPointsSpheres
