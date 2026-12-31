/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Binary
public import SharpDistanceProfilesRationalPointsSpheres.Shear

/-!
# Polar coordinates for the binary exclusion

At a signed coordinate pole the squared chord distance is twice the
integral axial deficit divided by height. A unit deficit is equivalent
to the two-square equation defining the candidate polar heights.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "S₂" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

theorem legs_allowed {j : ℕ} {w : primitive 2} : allowed (legClasses j) w ↔
    ∀ i : Fin 3, ¬ (2 : ℤ)^j ∣ w.val i.castSucc := by
  simp only [allowed,legClasses,mem_ofPred_eq,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_pow,Nat.cast_ofNat]

theorem three_legs (w : primitive 2) (p : Equiv.Perm (Fin 3)) :
    w.val 3 ^ 2 = w.val (p 0).castSucc ^ 2 +
      (w.val (p 1).castSucc ^ 2 + w.val (p 2).castSucc ^ 2) := by
  have h := w.property.2.1.trans (Equiv.sum_comp p (fun i => w.val i.castSucc^2)).symm
  simpa only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] using! h

theorem polar_chord (x : S₂) (i : Fin 3) (s : ℤ)
    (hx : ∀ l : Fin 3, x.val l = if l = i then (s : ℝ) else 0) (w : primitive 2) :
    dist x.val (direction w) ^ 2 =
      2 * ((w.val 3 - s * w.val i.castSucc : ℤ) : ℝ) / height w := by
  have hx' := x.property
  have hw := direction_sphere w
  simp only [EuclideanSpace.sphere_zero_eq 1 zero_le_one] at hx' hw
  simp only [mem_ofPred_eq,one_pow] at hx' hw
  have hdot : (∑ l : Fin 3, x.val l * direction w l) = (s : ℝ) * direction w i := by
    simp [hx, ite_mul]
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.sub_apply,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    hx',hw,mul_assoc,← Finset.mul_sum,hdot]
  push_cast
  change 1 - 2 * (s * ((w.val i.castSucc : ℝ) / height w)) + 1 =
    2 * (height w - s * w.val i.castSucc) / height w
  have h := (ht_pos w).ne'
  field_simp
  ring

theorem deficit_positive {j : ℕ} {w : primitive 2} (ha : allowed (legClasses j) w)
    (i : Fin 3) {s : ℤ} (hs : s^2 = 1) : 0 < w.val 3 - s * w.val i.castSucc := by
  have hd : (s*w.val i.castSucc)^2 = w.val i.castSucc^2 := by rw [mul_pow,hs,one_mul]
  have h₁ := coord_bound w i
  change |w.val i.castSucc| ≤ w.val 3 at h₁
  have h₂ := sq_le_sq.mpr (h₁.trans (le_abs_self _))
  have ht : 0 < w.val 3 := w.property.1
  by_contra hn
  have he : w.val i.castSucc ^ 2 = w.val 3^2 := by nlinarith
  obtain ⟨k,hk⟩ := exists_ne i
  exact legs_allowed.mp ha k ((vanishing_coord w hk.symm he).symm ▸ dvd_zero _)

theorem deficit_one {j : ℕ} {w : primitive 2} {T : ℝ} (ha : allowed (legClasses j) w)
    (ht : height w ≤ T) (i : Fin 3) {s : ℤ} (hs : s^2 = 1)
    (he : w.val 3 - s * w.val i.castSucc = 1) :
    ∃ k ∈ polarHeights j T, height w = k := by
  let p := Equiv.swap (0 : Fin 3) i
  have hp : p 0 = i := Equiv.swap_apply_left _ _
  have ht' : 0 < w.val 3 := w.property.1
  have hk : ((w.val 3).toNat : ℤ) = w.val 3 := Int.toNat_of_nonneg ht'.le
  have hu : height w = ((w.val 3).toNat : ℝ) := by
    rw [← Int.cast_natCast, hk]
    rfl
  have hd : w.val 3 - 1 = s * w.val i.castSucc := by linarith
  refine ⟨(w.val 3).toNat,⟨by omega,hu ▸ ht,w.val (p 1).castSucc,
    w.val (p 2).castSucc,?_,legs_allowed.mp ha _,legs_allowed.mp ha _,?_⟩,hu⟩
  · have hsq := congrArg (fun u : ℤ => u^2) hd
    dsimp at hsq
    rw [mul_pow,hs] at hsq
    have h := three_legs w p
    rw [hp] at h
    rw [hk]
    linarith
  · rw [hk,hd]
    intro h
    have he' := dvd_mul_of_dvd_right h s
    rw [← mul_assoc,← sq,hs,one_mul] at he'
    exact legs_allowed.mp ha i he'

theorem realize_polar {j H : ℕ} {T : ℝ} (hh : H ∈ polarHeights j T)
    (i : Fin 3) {s : ℤ} (hs : s^2 = 1) :
    ∃ w : primitive 2, allowed (legClasses j) w ∧ height w = H ∧
      w.val 3 - s * w.val i.castSucc = 1 := by
  obtain ⟨hH,_,a,b,he,ha,hb,hc⟩ := hh
  let p := Equiv.swap (0 : Fin 3) i
  have hp : p i = 0 := Equiv.swap_apply_right _ _
  let z : Fin 3 → ℤ := ![s*(H-1 : ℤ),a,b]
  let w := Fin.snoc (α := fun _ => ℤ) (z ∘ p) (H : ℤ)
  have hw : w ∈ primitive 2 := by
    refine ⟨by simp only [w,Fin.snoc_last]; exact_mod_cast hH,?_,?_⟩
    · simp only [w,Fin.snoc_last,Fin.snoc_castSucc,Function.comp_apply]
      rw [Equiv.sum_comp p (fun l => z l ^ 2)]
      have hz : ∑ l, z l ^ 2 = (s*(H-1 : ℤ))^2 + (a^2+b^2) := by
        simp [Fin.sum_univ_succ,z]
      rw [hz,mul_pow,hs]
      linarith
    · intro n hn
      have ht : (n : ℤ) ∣ (H : ℤ) := by simpa only [w,Fin.snoc_last] using hn (Fin.last 3)
      have hc' : (n : ℤ) ∣ s*(H-1 : ℤ) := by simpa [w,hp,z] using hn i.castSucc
      have hd := dvd_mul_of_dvd_right hc' s
      rw [← mul_assoc,← sq,hs,one_mul] at hd
      have h1 : (n : ℤ) ∣ 1 := by simpa using dvd_sub ht hd
      exact Nat.eq_one_of_dvd_one (by exact_mod_cast h1)
  refine ⟨⟨w,hw⟩,legs_allowed.mpr ?_,?_,?_⟩
  · intro l
    simp only [w,Fin.snoc_castSucc,Function.comp_apply]
    generalize p l = k
    fin_cases k
    · change ¬ (2 : ℤ)^j ∣ s*(H-1 : ℤ)
      intro h
      have hd := dvd_mul_of_dvd_right h s
      rw [← mul_assoc,← sq,hs,one_mul] at hd
      exact hc hd
    · exact ha
    · exact hb
  · simp only [height,w,Fin.snoc_last,Int.cast_natCast]
  · change w (Fin.last 3) - s * w i.castSucc = 1
    simp only [w,Fin.snoc_last,Fin.snoc_castSucc,Function.comp_apply,hp]
    change (H : ℤ) - s * (s*(H-1 : ℤ)) = 1
    rw [← mul_assoc,← sq,hs]
    ring

end SharpDistanceProfilesRationalPointsSpheres
