/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Shear

/-!
# Quadratic sequences of pairings

Starting from any one allowed vector, translate at a pole avoiding both it and
the center. Choosing the sign of the step makes the linear coefficient
nonnegative. The resulting quadratic progression gives infinitely many
positive pairings without first counting the orbits.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Set
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

theorem shear_pairing (v w : primitive d) (ha : allowed A w)
    {i j : Fin (d+1)} (hne : i ≠ j) {s : ℤ} (hs : s^2 = 1)
    (hw : 0 < w.val (Fin.last (d+1)) - s * w.val i.castSucc) (m : ℤ) (hm : (m : ZMod N) = 0) :
    let r := w.val (Fin.last (d+1)) - s * w.val i.castSucc
    let t := v.val (Fin.last (d+1)) - s * v.val i.castSucc
    ∃ u : primitive d, allowed A u ∧
      pairing v u = 2*t*r*m^2 + 2*(t * w.val j.castSucc - r * v.val j.castSucc)*m + pairing v w := by
  intro r t
  let z := 2*m*w.val j.castSucc + 2*m^2*r
  let u : primitive d :=
    ⟨Fin.snoc (α := fun _ => ℤ) (moved w i j (s*z) (2*m*r)) (w.val (Fin.last (d+1)) + z),
      shear_primitive w hne hs hw m⟩
  refine ⟨u,?_,?_⟩
  · have e : (fun k => (u.val k : ZMod N)) = fun k => (w.val k : ZMod N) := by
      funext k
      refine Fin.lastCases ?_ (fun l => ?_) k
      · simp [u,z,hm]
      · simp [u,moved,z,hm,apply_ite (Int.cast : ℤ → ZMod N)]
    unfold allowed
    rw [e]
    exact ha
  · simp only [pairing, u, Fin.snoc_last, Fin.snoc_castSucc, moved_dot]
    dsimp [z,t,r]
    ring

/-- A sufficient family for the growth and eventual overlap of the profile intervals. -/
theorem spectrum_quadratic (hd : 1 ≤ d) (hN : 1 ≤ N)
    (ha : ∃ w, allowed A w) (v : primitive d) :
    ∃ a b c : ℕ, 0 < a ∧ ∀ n : ℕ, 0 < n → a*n^2 + b*n + c ∈ spectrum A v := by
  obtain ⟨w,hw⟩ := ha
  obtain ⟨i,j,s,hij,hs,hv,hw'⟩ := common_pole hd v w
  let t := v.val (Fin.last (d+1)) - s * v.val i.castSucc
  let r := w.val (Fin.last (d+1)) - s * w.val i.castSucc
  let l := 2*(t * w.val j.castSucc - r * v.val j.castSucc)
  obtain ⟨m,hm,hm',hl⟩ : ∃ m : ℤ, (m : ZMod N) = 0 ∧ m ≠ 0 ∧ 0 ≤ l*m := by
    have hn : (0 : ℤ) < N := by omega
    by_cases h : 0 ≤ l
    · exact ⟨N,by simp,hn.ne',mul_nonneg h hn.le⟩
    · exact ⟨-(N : ℤ),by simp,neg_ne_zero.mpr hn.ne',
        mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h) (by omega)⟩
  have ha' : 0 < 2*t*r*m^2 :=
    mul_pos (mul_pos (mul_pos (by decide) hv) hw') (sq_pos_of_ne_zero hm')
  refine ⟨(2*t*r*m^2).toNat, (l*m).toNat, (pairing v w).toNat, by omega, ?_⟩
  intro n hn
  obtain ⟨u,hu,he⟩ := shear_pairing v w hw hij hs hw' (m*n) (by simp [hm])
  have hc := pairing_nonneg v w
  have hap : 0 < (2*t*r*m^2).toNat := by omega
  refine ⟨by positivity, u,hu,?_⟩
  rw [← show pairing v u = v.val (Fin.last (d+1)) * u.val (Fin.last (d+1)) -
      ∑ k : Fin (d+1), v.val k.castSucc * u.val k.castSucc from rfl, he]
  push_cast
  rw [Int.toNat_of_nonneg ha'.le, Int.toNat_of_nonneg hl, Int.toNat_of_nonneg hc]
  dsimp [l,t,r]
  ring

theorem spectrum_infinite (hd : 1 ≤ d) (hN : 1 ≤ N)
    (ha : ∃ w, allowed A w) (v : primitive d) : (spectrum A v).Infinite := by
  obtain ⟨a,b,c,h,hq⟩ := spectrum_quadratic hd hN ha v
  apply infinite_of_not_bddAbove
  rintro ⟨m,hm⟩
  have he := hm (hq (m+1) (Nat.succ_pos _))
  have hle : (m+1)^2 ≤ a * (m+1)^2 := Nat.le_mul_of_pos_left _ h
  nlinarith

end SharpDistanceProfilesRationalPointsSpheres
