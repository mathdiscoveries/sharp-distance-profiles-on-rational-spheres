/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Spectra
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Integral action on primitive rays

Realize each congruence motion over the integers. Its adjugate supplies
the inverse both for the common-divisor argument and for moving a pairing
back to the original representative.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Ix" d:max => Fin (d+2)
local notation "Mat" d:max => Matrix (Ix d) (Ix d) ℝ
open Matrix

theorem integral_motion {g : Mat d} (hg : g ∈ gamma d N) :
    ∃ M : Matrix (Ix d) (Ix d) ℤ, (Int.castRingHom ℝ).mapMatrix M = g ∧
      (Int.castRingHom (ZMod N)).mapMatrix M = 1 ∧ M.det = 1 := by
  choose z hz hz' using hg.2
  let M : Matrix (Ix d) (Ix d) ℤ := Matrix.of z
  have h : (Int.castRingHom ℝ).mapMatrix M = g := Matrix.ext fun i j => (hz i j).symm
  refine ⟨M,h,?_,?_⟩
  · ext i j
    rw [Matrix.one_apply]
    exact hz' i j
  · have he := (Int.castRingHom ℝ).map_det M
    rw [h,hg.1.1] at he
    exact_mod_cast (show (M.det : ℝ) = 1 from he)

theorem gamma_one (d N : ℕ) : (1 : Mat d) ∈ gamma d N := by
  refine ⟨by simp [motions], fun i j => ?_⟩
  by_cases h : i = j
  · exact ⟨1, by subst j; simp, by simp [h]⟩
  · exact ⟨0, by simp [h], by simp [h]⟩

theorem gamma_adj {g : Mat d} (hg : g ∈ gamma d N) : g.adjugate ∈ gamma d N := by
  have hi : g * g.adjugate = 1 := by rw [mul_adjugate,hg.1.1,one_smul]
  refine ⟨⟨by rw [det_adjugate,hg.1.1,one_pow],?_,?_⟩,?_⟩
  · intro x y
    rw [← hg.1.2.1 (g.adjugate.mulVec x) (g.adjugate.mulVec y),
      mulVec_mulVec,mulVec_mulVec,hi,one_mulVec,one_mulVec]
  · intro x
    rw [← hg.1.2.2 (g.adjugate.mulVec x), mulVec_mulVec,hi,one_mulVec]
  · obtain ⟨M,hM,hZ,_⟩ := integral_motion hg
    have hr := (Int.castRingHom ℝ).map_adjugate M
    have hz := (Int.castRingHom (ZMod N)).map_adjugate M
    rw [hM] at hr
    rw [hZ,adjugate_one] at hz
    intro i j
    refine ⟨M.adjugate i j,congrFun (congrFun hr.symm i) j,?_⟩
    rw [← Matrix.one_apply]
    exact congrFun (congrFun hz i) j

theorem future_cast (x : Ix d → ℤ) :
    future d (fun i => (x i : ℝ)) ↔
      0 < x (Fin.last (d+1)) ∧
      x (Fin.last (d+1))^2 = ∑ i : Fin (d+1), x i.castSucc^2 := by
  unfold future lorentz
  rw [sub_eq_zero]
  simp only [← sq]
  norm_cast

theorem gamma_image {g : Mat d} (hg : g ∈ gamma d N) (v : primitive d) :
    ∃ w : primitive d, g.mulVec (fun k => (v.val k : ℝ)) = (fun k => (w.val k : ℝ)) ∧
      (fun k => (w.val k : ZMod N)) = (fun k => (v.val k : ZMod N)) := by
  obtain ⟨M,hM,hZ,hdet⟩ := integral_motion hg
  let u := M.mulVec v.val
  have hu : g.mulVec (fun k => (v.val k : ℝ)) = (fun k => (u k : ℝ)) := by
    rw [← hM]
    exact funext fun k => ((Int.castRingHom ℝ).map_mulVec M v.val k).symm
  have hf := (future_cast u).mp (hu ▸ (hg.1.2.2 _).mpr
    ((future_cast v.val).mpr ⟨v.property.1,v.property.2.1⟩) :
    future d (fun k => (u k : ℝ)))
  have hp : ∀ n : ℕ, (∀ i, (n : ℤ) ∣ u i) → n = 1 := by
    intro n hn
    have he : M.adjugate.mulVec u = v.val := by
      rw [show u = M.mulVec v.val by rfl,mulVec_mulVec,adjugate_mul,hdet,one_smul,one_mulVec]
    apply v.property.2.2
    intro i
    rw [← he]
    unfold Matrix.mulVec dotProduct
    apply Finset.dvd_sum
    exact fun j _ => dvd_mul_of_dvd_right (hn j) _
  refine ⟨⟨u,hf.1,hf.2,hp⟩,hu,?_⟩
  funext k
  have he := (Int.castRingHom (ZMod N)).map_mulVec M v.val k
  rw [RingHom.mapMatrix_apply] at hZ
  rw [hZ,one_mulVec] at he
  exact he

theorem allowed_orbit {v w : primitive d} (h : w ∈ orbit N v) :
    allowed A w ↔ allowed A v := by
  obtain ⟨g,hg,he⟩ := h
  obtain ⟨u,hu,hz⟩ := gamma_image hg v
  have huw : u = w := by
    apply Subtype.ext
    funext k
    exact_mod_cast congrFun (hu.symm.trans he) k
  subst w
  unfold allowed
  rw [hz]

theorem orbit_back {v w : primitive d} (h : w ∈ orbit N v) : v ∈ orbit N w := by
  obtain ⟨g,hg,he⟩ := h
  refine ⟨_,gamma_adj hg,?_⟩
  rw [← he,mulVec_mulVec,adjugate_mul,hg.1.1,one_smul,one_mulVec]

theorem pairing_cast (v u : primitive d) :
    lorentz d (fun i => (v.val i : ℝ)) (fun i => (u.val i : ℝ)) = (pairing v u : ℝ) := by
  unfold lorentz pairing
  push_cast
  rfl

theorem spectrum_transport {v w : primitive d} (h : w ∈ orbit N v) :
    spectrum A v ⊆ spectrum A w := by
  obtain ⟨g,hg,he⟩ := h
  rintro n ⟨hn,u,ha,hu⟩
  obtain ⟨t,ht,hz⟩ := gamma_image hg u
  refine ⟨hn,t,by unfold allowed; rw [hz]; exact ha,?_⟩
  have he' := hg.1.2.1 (fun i => (v.val i : ℝ)) (fun i => (u.val i : ℝ))
  rw [he,ht,pairing_cast,pairing_cast] at he'
  exact (show pairing w t = pairing v u by exact_mod_cast he').trans hu

theorem orbit_spectra (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    (v : primitive d) : (spectrum A v).Infinite ∧
      ∀ w ∈ orbit N v, (allowed A w ↔ allowed A v) ∧ spectrum A w = spectrum A v :=
  ⟨spectrum_infinite hd hN ha v,fun _ h =>
    ⟨allowed_orbit h,Subset.antisymm (spectrum_transport (orbit_back h)) (spectrum_transport h)⟩⟩

end SharpDistanceProfilesRationalPointsSpheres
