/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.ThickFrames
public import SharpDistanceProfilesRationalPointsSpheres.Dirichlet

/-!
# Two alternatives for a spherical boost

A short integral vector gives a small cap centered at a primitive
direction. Otherwise one can prescribe the orbit of the center at
the cost of increasing the cap size.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1
local notation "Ix" d:max => Fin (d+2)
local notation "Mat" d:max => Matrix (Ix d) (Ix d) ℝ
local notation "ZMat" d:max => Matrix (Ix d) (Ix d) ℤ
local notation "last" d:max => Fin.last (d+1)
open Matrix
local notation "realM" => (RingHom.mapMatrix (Int.castRingHom ℝ))
local notation "realV" => (fun (z : Ix d → ℤ) (i : Ix d) => (z i : ℝ))

theorem short_alternative (hN : 1 ≤ N) (u : primitive d) {a : ℝ} (ha : 0 < a)
    (ha' : (d+2 : ℝ)*a < 1) (ha1 : a < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : Mat d,
      (∀ x y, lorentz d (g *ᵥ x) (g *ᵥ y) = lorentz d x y) →
      (∃ v : primitive d, ∀ i, |(g *ᵥ realV v.val) i| ≤ a) ∨
      ∃ v ∈ orbit N u, ∀ i, |(g *ᵥ realV v.val) i| ≤ C := by
  obtain ⟨B,hB,h⟩ := bounded_frame (d+2) ha
  let X := {g : Mat d // (∀ x y, lorentz d (g *ᵥ x) (g *ᵥ y) = lorentz d x y) ∧
      ∀ z : Ix d → ℤ, z ≠ 0 → ∃ i, a ≤ |(g *ᵥ realV z) i|}
  choose M hm hb using fun g : X => h g.val (form_det g.property.1) g.property.2
  obtain ⟨C,hC,hc⟩ := framed_orbit (fun g : X => g.val) M hN u hB
    (fun g => g.property.1) hm hb
  refine ⟨C,hC,fun g hg => ?_⟩
  by_cases hs : ∀ z : Ix d → ℤ, z ≠ 0 → ∃ i, a ≤ |(g *ᵥ realV z) i|
  · exact Or.inr (hc ⟨g,hg,hs⟩)
  exact Or.inl (small_primitive hg ha' ha1 hs)

theorem cap_alternative (hN : 1 ≤ N) (u : primitive d) {a : ℝ} (ha : 0 < a)
    (ha' : (d+2 : ℝ)*a < 1) (ha1 : a < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 2 ≤ U → ∀ x : Sphere d,
      (∃ v : primitive d, height v ≤ a*U ∧
        dist x.val (direction v) < 3*a / Real.sqrt (height v*(a*U))) ∨
      ∃ v ∈ orbit N u, height v ≤ C*U ∧
        dist x.val (direction v) < 3*C / Real.sqrt (height v*(C*U)) := by
  obtain ⟨C,hC,h⟩ := short_alternative hN u ha ha' ha1
  refine ⟨C,hC,fun U hu x => ?_⟩
  have hu' : 0 < U := by linarith
  obtain ⟨g,hg,ht⟩ := sphere_boost x hu'
  have aux {B : ℝ} (hb : 0 < B) (v : primitive d)
      (hv : ∀ i, |(g *ᵥ realV v.val) i| ≤ B) :
      height v ≤ B*U ∧ dist x.val (direction v) < 3*B / Real.sqrt (height v*(B*U)) := by
    have hs := (le_abs_self _).trans (hv (last d))
    rw [(ht _).1] at hs
    change ((U^2+1)*height v - (U^2-1)*
      (∑ i : Fin (d+1), (v.val i.castSucc : ℝ) * x.val i)) / (2*U) ≤ B at hs
    rw [chord_cross] at hs
    obtain ⟨hh,hd⟩ := boost_bounds hu hb (ht_pos v) hs
    have hp := ht_pos v
    refine ⟨hh,(lt_div_iff₀ (by positivity)).2 ?_⟩
    rw [mul_comm]
    apply hd.trans_lt
    apply Real.sqrt_lt' (by positivity) |>.2
    nlinarith [sq_pos_of_pos hb]
  rcases h g hg with ⟨v,hv⟩|⟨v,hi,hv⟩
  · exact Or.inl ⟨v,aux ha v hv⟩
  exact Or.inr ⟨v,hi,aux hC v hv⟩

end SharpDistanceProfilesRationalPointsSpheres
