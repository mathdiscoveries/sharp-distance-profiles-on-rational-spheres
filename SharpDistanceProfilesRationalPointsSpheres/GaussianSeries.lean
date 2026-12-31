/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.CharacterSeries
public import SharpDistanceProfilesRationalPointsSpheres.ChartLimit
public import SharpDistanceProfilesRationalPointsSpheres.PermissionCount

/-!
# Evaluation of the Gaussian series and the total orbit density

The term at the origin vanishes by the field convention for inversion.
Grouping by norm therefore reduces the series to the shell calculation.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology
local notation "GZ" => GaussianInt

local notation "NZ" => {a : GZ // a ≠ 0}

theorem gaussian_series : HasSum (fun a : NZ => ((a.val.norm : ℝ)^2)⁻¹)
    (4 * ((∑' l, catalanTerm l) * (Real.pi^2 / 6))) := by
  let f (z : GZ) := ((z.norm : ℝ)^2)⁻¹
  let g (z : GZ) := z.norm.natAbs
  have he (n : ℕ) : g ⁻¹' {n} = ↑(normShell n) := by
    ext z
    rw [Finset.mem_coe,mem_normShell]
    change z.norm.natAbs = n ↔ _
    rw [← Int.natCast_inj,GaussianInt.abs_natCast_norm]
  have hr (n : ℕ) : (∑' z : g ⁻¹' {n}, f z) = (normShell n).card * ((n:ℝ)^2)⁻¹ := by
    rw [he,Finset.tsum_subtype' _ f]
    convert Finset.sum_const (s := normShell n) (((n:ℝ)^2)⁻¹) using 1
    · exact Finset.sum_congr rfl fun z hz => by simp only [f,mem_normShell.mp hz,Int.cast_natCast]
    rw [nsmul_eq_mul]
  have hs : Summable f := by
    rw [summable_partition (s := fun n => g ⁻¹' {n}) (by intro z; unfold f; positivity)
      (fun z => ⟨g z,rfl,fun n hn => (show g z = n from hn).symm⟩)]
    refine ⟨fun n => ?_,shell_series.summable.congr fun n => (hr n).symm⟩
    rw [he]
    exact (hasSum_fintype _).summable
  have hv := hs.hasSum.tsum_fiberwise g
  have eq : (∑' z, f z) = 4 * ((∑' l, catalanTerm l) * (Real.pi^2 / 6)) :=
    (hv.congr_fun fun n => (hr n).symm).unique shell_series
  rw [← eq]
  refine (Subtype.coe_injective.hasSum_iff (f := f) ?_).mpr hs.hasSum
  intro z hz
  have h : z = 0 := by by_contra h; exact hz ⟨⟨z,h⟩,rfl⟩
  simp [f,h]

theorem binary_total (hN : 1 ≤ N)
    (hc : ∀ i ∈ range (orbit (d := 2) N), Tendsto (scaledCount i) atTop (𝓝 (density i))) :
    (∑' o : ↥(range (orbit (d := 2) N)), density o.val) = 3 / (2 * ∑' l, catalanTerm l) := by
  have hl := permission_count (A := univ) hN hc (F := fun _ => 1)
    (fun v => by simp [allowed])
  simp only [mul_one,show {v : primitive 2 | allowed (N := N) univ v} = univ by
    ext; simp [allowed]] at hl
  have H := chart_asymptotic hl gaussian_series
  have hG := catalan_pos
  apply (eq_div_iff (by positivity)).mpr
  apply mul_right_cancel₀ (show Real.pi^2 ≠ 0 by positivity)
  linear_combination 3 * H

end SharpDistanceProfilesRationalPointsSpheres
