/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.BallFour
public import SharpDistanceProfilesRationalPointsSpheres.HopfFibers

/-!
# Four-square count grouped by Gaussian factor

Discard the origin before using the fiber equivalence, so that the
Gaussian factor ranges over the punctured plane.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

open scoped Topology
local notation "GZ" => GaussianInt

theorem lattice_indicator {ι : Type} (f : ι → ℝ) (T : ℝ) :
    (Nat.card ↥{i | f i ≤ T} : ℝ) = ∑' i, if f i ≤ T then (1:ℝ) else 0 := by
  rw [← mul_one (Nat.card _ : ℝ),← nsmul_eq_mul,← tsum_const,
    tsum_subtype {i | f i ≤ T} (fun _ => (1 : ℝ))]
  simp [Set.indicator]

theorem pair_count :
    Tendsto (fun T : ℝ => (∑' z : {z : GZ × GZ // z ≠ 0},
      if (z.val.1.norm : ℝ) + z.val.2.norm ≤ T then (1:ℝ) else 0) / T^2)
      atTop (𝓝 (Real.pi^2/2)) := by
  let e : (GZ × GZ) ≃ (Fin 4 → ℤ) :=
    { toFun := fun z => ![z.1.re,z.1.im,z.2.re,z.2.im]
      invFun := fun x => (⟨x 0,x 1⟩,⟨x 2,x 3⟩)
      left_inv := fun z => rfl
      right_inv := fun x => by funext i; fin_cases i <;> rfl }
  let F (z : GZ × GZ) : ℝ := (z.1.norm : ℝ) + z.2.norm
  have eq (z) : ∑ i, ((e z) i : ℝ)^2 = F z := by
    change (∑ i : Fin 4, (![z.1.re,z.1.im,z.2.re,z.2.im] i : ℝ)^2) = F z
    simp [F,Fin.sum_univ_succ,Zsqrtd.norm_def]
    ring
  have hl := ball_four_count.sub (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop
    (tendsto_pow_atTop (by decide : 2 ≠ 0)))
  rw [sub_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  let f (z : GZ × GZ) : ℝ := if F z ≤ T then 1 else 0
  have hs : Summable f := by
    obtain ⟨m,hm⟩ := exists_int_gt (Real.sqrt T)
    have hf : {x : Fin 4 → ℤ | ∀ i, x i ∈ Icc (-m) m}.Finite :=
      Set.Finite.pi' (t := fun _ => Icc (-m) m) (fun _ => finite_Icc _ _)
    apply summable_of_ne_finset_zero (s := (hf.preimage e.injective.injOn).toFinset)
    intro z hz
    apply ite_eq_right
    intro h
    apply hz
    rw [Set.Finite.mem_toFinset]
    intro i
    have hi : ((e z) i : ℝ)^2 ≤ T :=
      (Finset.single_le_sum (f := fun j => ((e z) j : ℝ)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans ((eq z).trans_le h)
    apply abs_le.mp
    exact_mod_cast (Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hi :
      |((e z) i : ℝ)|^2 ≤ T)).trans hm.le
  rw [lattice_indicator (fun x : Fin 4 → ℤ => ∑ i, (x i : ℝ)^2), ← e.tsum_eq]
  simp_rw [eq]
  change (∑' z, f z) / T^2 - 1 / T^2 = (∑' z : {z : GZ × GZ // z ≠ 0}, f z.val) / T^2
  rw [← sub_div,hs.tsum_eq_add_tsum_ite (0 : GZ × GZ)]
  have h0 : f 0 = 1 := by simp [f,F,hT.le]
  rw [h0,add_sub_cancel_left]
  erw [tsum_subtype {z : GZ × GZ | z ≠ 0} f]
  congr 1
  apply tsum_congr
  intro z
  by_cases hz : z = 0 <;> simp [Set.indicator,hz]
end SharpDistanceProfilesRationalPointsSpheres
