/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Closest

/-!
# A finite set of possible nearest endpoints

On the positive part of a profile a closest radius comes from the center or
from an endpoint of an interval starting below twice the support radius.
The number of candidates is independent of the fraction and the spectrum.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


theorem profile_endpoints {B : Set ℕ} {β R : ℝ} (hr : Ici R ⊆ radial B β)
    (hR : 0 ≤ R) (e : Prop) {m : ℕ} (hm : (2*R)^2 < m) :
    ∃ P : Finset ℝ, P.card ≤ 1 + m + m ∧
      ∀ y : ℝ, 0 ≤ y → 0 < profile B β e y →
        ∃ q ∈ P, profile B β e y = |y-q| := by
  let a := fun n : ℕ => Real.sqrt (2 * (n:ℝ))
  let b := fun n : ℕ => a n / Real.sqrt β
  let F := Finset.range m
  refine ⟨insert 0 (F.image a) ∪ F.image b, ?_, ?_⟩
  · refine Finset.card_union_le _ _ |>.trans (Nat.add_le_add ?_ ?_)
    · apply (Finset.card_insert_le _ _).trans
      have h : (F.image a).card ≤ m := (Finset.card_image_le.trans (Finset.card_range _).le)
      omega
    · exact Finset.card_image_le.trans (Finset.card_range _).le
  intro y hy hp
  have hyR : y < R := lt_of_not_ge fun h => hp.ne' (profile_zero e (hr h))
  rcases closest_radius hr hR e hy with ⟨_,he⟩ | ⟨r,⟨n,hn,h1,h2⟩,hb,he⟩
  · exact ⟨0,Finset.mem_union_left _ (Finset.mem_insert_self ..),by rw [he,sub_zero,abs_of_nonneg hy]⟩
  change a n ≤ r at h1
  change β = 0 ∨ r ≤ b n at h2
  have hnF : n ∈ F := by
    apply Finset.mem_range.mpr
    have ha : a n ≤ 2*R := by linarith
    have hs : (a n)^2 = 2 * (n:ℝ) := Real.sq_sqrt (by positivity)
    have hu := pow_le_pow_left₀ (show 0 ≤ a n by unfold a; positivity) ha 2
    have : (n:ℝ) < m := by linarith
    exact_mod_cast this
  have hdist : ∀ q ∈ radial B β, profile B β e y ≤ |y-q| := by
    intro q hq
    rw [← Real.dist_eq]
    apply Metric.infDist_le_dist_of_mem
    split
    · exact mem_insert_of_mem _ hq
    · exact hq
  have hnot : y ∉ radial B β := fun h => hp.ne' (profile_zero e h)
  by_cases ha : y ≤ a n
  · have hmem : a n ∈ radial B β :=
      ⟨n,hn,le_rfl,h2.imp_right (fun h => h1.trans h)⟩
    refine ⟨a n,Finset.mem_union_left _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ hnF)),le_antisymm (hdist _ hmem) ?_⟩
    rw [he,abs_of_nonpos (sub_nonpos.mpr ha),abs_of_nonpos (sub_nonpos.mpr (ha.trans h1))]
    linarith
  have ha' := le_of_not_ge ha
  rcases h2 with hz|hu
  · exact False.elim (hnot ⟨n,hn,ha',Or.inl hz⟩)
  have hl : b n ≤ y := le_of_not_ge fun h => hnot ⟨n,hn,ha',Or.inr h⟩
  refine ⟨b n,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hnF),
    le_antisymm (hdist _ ⟨n,hn,h1.trans hu,Or.inr le_rfl⟩) ?_⟩
  rw [he,abs_of_nonneg (sub_nonneg.mpr hl),abs_of_nonneg (sub_nonneg.mpr (hu.trans hl))]
  linarith

end SharpDistanceProfilesRationalPointsSpheres
