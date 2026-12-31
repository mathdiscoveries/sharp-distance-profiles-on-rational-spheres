/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.LayerChord
public import SharpDistanceProfilesRationalPointsSpheres.BufferScale

/-!
# Realizing a bounded scaled radius in the height window

For centers below a sufficiently small fixed fraction of the upper
endpoint, adjust the real target, round in the prescribed pairing
layer and combine the two chord errors.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1

theorem window_layers (hd : 1 ≤ d) (hN : 1 ≤ N) (A : Set (Fin (d+2) → ZMod N))
    {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    ∀ F : ℝ, 0 ≤ F → ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ᶠ T in (atTop : Filter ℝ), ∀ L ∈ Icc 0 (ρ*T),
        ∀ v : primitive d, height v ≤ δ*T →
        ∀ z : Sphere d, ∀ r ∈ radial (spectrum A v) (L/T), r ≤ F →
          Real.sqrt (height v * T) * dist z.val (direction v) = r →
          ∃ w, inWindow A L T w ∧ dist z.val (direction w) ≤ C/T := by
  intro F hF
  obtain ⟨D,hD,hm⟩ := layer_chord hN A F
  obtain ⟨η,δ,hη,hδ,hs⟩ := buffer_scale hF hρ hD
  refine ⟨δ,(F*D+2*F^2+D)/η^2,hδ,by positivity,?_⟩
  filter_upwards [hs] with T ht
  obtain ⟨hT,hFT,ht⟩ := ht
  intro L hL v hv z r hr hf hz
  obtain ⟨n,hn,hb,K,hK,hk,htk,he⟩ := radius_height hT hL.1 hr hf
  obtain ⟨ha,ha'⟩ := ht L hL K hk htk _ (ht_pos v) hv
  let H := η * Real.sqrt T
  have hH : 0 < H := by unfold H; positivity
  have hE : 0 ≤ D*Real.sqrt (height v) := by positivity
  obtain ⟨p,hp,hp',hq⟩ := buffer_interval (k := Real.sqrt K)
    ⟨Real.sqrt_le_sqrt hK.1,Real.sqrt_le_sqrt hK.2⟩ hE ha ha'
  have h1 : 1 ≤ Real.sqrt (height v) :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt (ht_pos v).le,one_pow]; exact ht_one v) (by positivity)
  obtain ⟨y,hy,hzy⟩ := move_chord hd v z h1 hH hFT
    (show H ≤ Real.sqrt K by unfold H; linarith)
    hp' ⟨Real.sqrt_nonneg _,Real.sqrt_le_iff.mpr ⟨hF,hb⟩⟩
    (lift_height v z hT hk hz he) hp
  obtain ⟨w,hw,hwp,hw'⟩ := hm v n hn hb p (hH.trans_le hp') y hy
  obtain ⟨⟨hl,hu⟩,hh⟩ := hq _ hwp
  have hV := ht_pos w
  refine ⟨w,⟨hw,?_,?_⟩,?_⟩
  · simpa only [Real.sq_sqrt hL.1,Real.sq_sqrt hV.le] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hl 2
  · simpa only [Real.sq_sqrt hT.le,Real.sq_sqrt hV.le] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hu 2
  have hu' : H^2 ≤ p * Real.sqrt (height w) := by
    rw [sq]
    exact mul_le_mul hp' hh hH.le (hH.le.trans hp')
  rw [le_div_iff₀ hT,le_div_iff₀ (by positivity : 0 < η^2)]
  rw [mul_comm _ (η^2),← mul_assoc, mul_right_comm,← Real.sq_sqrt hT.le,← mul_pow]
  calc
    _ ≤ H^2 * (dist z.val y.val + dist y.val (direction w)) :=
      mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (sq_nonneg H)
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add hzy ((mul_le_mul_of_nonneg_right hu' dist_nonneg).trans hw')

end SharpDistanceProfilesRationalPointsSpheres
