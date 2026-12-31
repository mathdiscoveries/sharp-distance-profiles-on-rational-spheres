/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.ThickFrames
public import SharpDistanceProfilesRationalPointsSpheres.MotionGroup

/-!
# Congruence reduction of bounded frames

Marking by a short ray ensures that the integral change of frame
preserves time orientation. Here the vector to be bounded is the time basis vector.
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

local notation "π₀" d:max N:max => Quotient.mk (cosetRel d N)

local notation "realM" => (RingHom.mapMatrix (Int.castRingHom ℝ))
local notation "realV" => (fun (z : Ix d → ℤ) (i : Ix d) => (z i : ℝ))

theorem framed_time {X : Type} (g : X → Mat d) (M : X → ZMat d)
    (hN : 1 ≤ N) (u : primitive d) {B : ℝ} (hB : 0 < B)
    (hg : ∀ p x y, lorentz d (g p *ᵥ x) (g p *ᵥ y) = lorentz d x y)
    (hm : ∀ p, (M p).det ≠ 0)
    (hb : ∀ p i j, |(g p * realM (M p)) i j| ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ p, ∃ b ∈ gamma d N, |(g p * b) (last d) (last d)| ≤ C := by
  obtain ⟨D,_,hs⟩ := short_ray u
  choose z hz using fun p => hs (g p) (hg p)
  let m := ⌈Nat.factorial (d+2) • B ^ (d+2)⌉₊
  have hd (p) : (M p).det.natAbs ≤ m := frame_det_bound (form_det (hg p)) (hb p)
  let U := N * Nat.factorial m
  have hu : 0 < U := Nat.mul_pos hN (Nat.factorial_pos _)
  have : NeZero U := ⟨hu.ne'⟩
  have hdet : (range fun p => (M p).det).Finite := by
    refine (finite_Icc (-(m : ℤ)) m).subset ?_
    rintro _ ⟨p,rfl⟩
    apply abs_le.mp
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (hd p)
  have hr : (range fun p => fun i j => (M p i j : ZMod U)).Finite :=
    finite_univ.subset (subset_univ _)
  have hgram := finite_grams M (fun p => bounded_gram_entries (hg p) (hb p))
  have hv : (range fun p => fun i => lorentz d ((realM (M p)).col i) (realV (z p).val)).Finite := by
    refine finite_integral_range (C := (d+2 : ℝ)*(B*D)) ?_ ?_
    · intro p i
      rw [← hg p]
      exact form_bound (fun k => hb p k i) (hz p)
    exact fun p i => integral_form ((M p).col i) (z p).val
  have hf := finite_joint hdet (finite_joint hr (finite_joint hgram hv))
  let F := fun p => ((M p).det, (fun i j => (M p i j : ZMod U)),
    (fun ij : Ix d × Ix d => lorentz d ((realM (M p)).col ij.1) ((realM (M p)).col ij.2)),
    (fun i => lorentz d ((realM (M p)).col i) (realV (z p).val)))
  have : Finite (range F) := hf.to_subtype
  let rep := fun i : range F => i.property.choose
  choose c hc using fun i => frame_surjective (hm (rep i)) (e₀ d)
  obtain ⟨K,hK⟩ := (finite_range (fun i => ∑ k, |c i k|)).bddAbove
  refine ⟨max 1 (B*K),by positivity,?_⟩
  intro p
  let i : range F := ⟨_,mem_range_self p⟩
  have he : F (rep i) = F p := i.property.choose_spec
  obtain ⟨he,hr',hg',hv'⟩ := (show (M (rep i)).det = (M p).det ∧
      (fun k l => (M (rep i) k l : ZMod U)) = (fun k l => (M p k l : ZMod U)) ∧
      (F (rep i)).2.2.1 = (F p).2.2.1 ∧ (F (rep i)).2.2.2 = (F p).2.2.2 from
    ⟨(Prod.mk.inj he).1,(Prod.mk.inj (Prod.mk.inj he).2).1,
      Prod.mk.inj (Prod.mk.inj (Prod.mk.inj he).2).2⟩)
  have hdiv : (N : ℤ)*(M (rep i)).det ∣ (U : ℤ) := by
    unfold U
    rw [Nat.cast_mul]
    exact mul_dvd_mul_left _ (Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr
      (Nat.dvd_factorial (Int.natAbs_pos.mpr (hm _)) (hd _))))
  obtain ⟨Q,hQ,hq,_⟩ := matched_motion (v := z (rep i)) (w := z p)
    (hm (rep i)) he.symm hdiv (fun k l => congrFun (congrFun hr' k) l)
    (fun k l => congrFun hg' (k,l)) (fun k => congrFun hv' k)
  refine ⟨Q,hQ,?_⟩
  have hc' : ((g p * Q) *ᵥ e₀ d) (last d) = (g p * Q) (last d) (last d) := by
    simp
  rw [← hc',← hc i,mulVec_mulVec,Matrix.mul_assoc,hq]
  refine le_trans ?_ (le_max_right _ _)
  change |∑ k, (g p * realM (M p)) (last d) k * c i k| ≤ B * K
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK (mem_range_self i)) hB.le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hb p (last d) k) (abs_nonneg _)


end SharpDistanceProfilesRationalPointsSpheres
