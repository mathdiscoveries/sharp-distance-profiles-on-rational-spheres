/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Overlap

/-!
# Large admissible polar heights

With transverse legs 1 and 4n+2 the axial leg is 8n²+8n+2.
None of the three legs is divisible by four. The resulting heights
meet every sufficiently large fixed-fraction window.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

theorem polar_family {j : ℕ} (hj : 3 ≤ j) (n : ℕ) :
    let k : ℕ := 8*n^2 + 8*n + 3
    k ∈ polarHeights j k := by
  intro k
  have hd : (4 : ℤ) ∣ 2^j := pow_dvd_pow 2 (show 2 ≤ j by omega)
  refine ⟨by dsimp [k]; omega,le_rfl,1,4*n+2,?_,?_,?_,?_⟩
  · dsimp [k]
    ring
  · exact fun h => (by have := hd.trans h; omega)
  · exact fun h => (by have := hd.trans h; omega)
  · dsimp [k]
    intro h
    have := hd.trans h
    omega

theorem large_polar_heights {j : ℕ} (hj : 3 ≤ j) {ρ : ℝ} (hρ : ρ < 1) :
    ∀ᶠ T in (atTop : Filter ℝ), ∃ H : ℕ, IsGreatest (polarHeights j T) H ∧
      ρ*T ≤ (H : ℝ) ∧ T ≤ 2*(H : ℝ) := by
  let B := {k : ℕ | k ∈ polarHeights j k}
  have h : max ρ (1/2) ∈ Ico (0 : ℝ) 1 :=
    ⟨le_max_of_le_right (by norm_num),max_lt hρ (by norm_num)⟩
  obtain ⟨X,_,hx⟩ := quadratic_window (B := B) h
    ⟨8,8,3,by decide,fun n _ => polar_family hj n⟩
  filter_upwards [eventually_ge_atTop X,eventually_ge_atTop (0 : ℝ)] with T ht ht'
  obtain ⟨k,hk,hl,hu⟩ := hx T ht
  have hk' : k ∈ polarHeights j T := ⟨hk.1,hu,hk.2.2⟩
  have hf : (polarHeights j T).Finite := by
    obtain ⟨n,hn⟩ := exists_nat_gt T
    exact (finite_Iic n).subset fun i hi => Nat.cast_le.mp (hi.2.1.trans hn.le)
  obtain ⟨H,hH,hm⟩ := hf.toFinset.exists_max_image id ⟨k,hf.mem_toFinset.mpr hk'⟩
  have hmax : IsGreatest (polarHeights j T) H :=
    ⟨hf.mem_toFinset.mp hH,fun i hi => hm i (hf.mem_toFinset.mpr hi)⟩
  have hb := hl.trans (Nat.cast_le.mpr (hmax.2 hk'))
  have e := (mul_le_mul_of_nonneg_right (le_max_right _ _) ht').trans hb
  exact ⟨H,hmax,(mul_le_mul_of_nonneg_right (le_max_left _ _) ht').trans hb,by linarith⟩

end SharpDistanceProfilesRationalPointsSpheres
