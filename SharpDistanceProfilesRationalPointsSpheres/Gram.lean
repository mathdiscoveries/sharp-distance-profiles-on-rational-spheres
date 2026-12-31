/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Short

/-!
# Integral Gram matrices and short isotropic combinations

Only finitely many Gram matrices occur among bounded frames. Each has
a nonzero integral isotropic combination by applying the adjugate to
a fixed primitive vector. Selecting one combination per matrix gives a
uniform bound on its coefficients.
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
local notation "realM" => (RingHom.mapMatrix (Int.castRingHom ℝ))
local notation "realV" => (fun (z : Ix d → ℤ) (i : Ix d) => (z i : ℝ))

theorem finite_integral_range {P I : Type} [Finite I] {f : P → I → ℝ}
    {C : ℝ} (hb : ∀ p i, |f p i| ≤ C) (hz : ∀ p i, ∃ n : ℤ, f p i = n) :
    (range f).Finite := by
  obtain ⟨m,hm⟩ := exists_int_gt C
  have hs := (finite_Icc (-m) m).image (fun z : ℤ => (z : ℝ))
  refine (Set.Finite.pi' (t := fun _ : I => _) (fun _ => hs)).subset ?_
  rintro _ ⟨p,rfl⟩ i
  obtain ⟨n,hn⟩ := hz p i
  have h := (hb p i).trans hm.le
  rw [hn] at h
  exact ⟨n,abs_le.mp (show |n| ≤ m by exact_mod_cast h),hn.symm⟩

theorem finite_grams {P : Type} (M : P → ZMat d) {C : ℝ}
    (hb : ∀ p i j, |lorentz d ((realM (M p)).col i) ((realM (M p)).col j)| ≤ C) :
    (range fun p => fun ij : Ix d × Ix d =>
      lorentz d ((realM (M p)).col ij.1) ((realM (M p)).col ij.2)).Finite := by
  refine finite_integral_range (C := C) ?_ ?_
  · exact fun p ij => hb p ij.1 ij.2
  exact fun p ij => integral_form ((M p).col ij.1) ((M p).col ij.2)

theorem frame_isotropic (v : primitive d) {M : ZMat d} (hm : M.det ≠ 0) :
    ∃ c : Ix d → ℤ, c ≠ 0 ∧
      lorentz d (realM M *ᵥ realV c) (realM M *ᵥ realV c) = 0 := by
  let c := M.adjugate *ᵥ v.val
  have h : M *ᵥ c = M.det • v.val := by
    unfold c
    rw [mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec]
  have hc : c ≠ 0 := by
    intro e
    rw [e,mulVec_zero] at h
    exact (mul_ne_zero hm v.property.1.ne') (congrFun h.symm (last d))
  have hr : realM M *ᵥ realV c = (M.det : ℝ) • realV v.val := by
    have he : realM M *ᵥ realV c = realV (M *ᵥ c) :=
      funext fun k => ((Int.castRingHom ℝ).map_mulVec M c k).symm
    rw [he,h]
    funext k
    simp
  refine ⟨c,hc,?_⟩
  rw [hr,form_scale,form_comm,form_scale,
    ((future_cast v.val).mpr ⟨v.property.1,v.property.2.1⟩).2,mul_zero,mul_zero]

theorem bounded_isotropic (v : primitive d) (C : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ZMat d, M.det ≠ 0 →
      (∀ i j, |lorentz d ((realM M).col i) ((realM M).col j)| ≤ C) →
      ∃ c : Ix d → ℤ, c ≠ 0 ∧
        lorentz d (realM M *ᵥ realV c) (realM M *ᵥ realV c) = 0 ∧
        ∑ i, |(c i : ℝ)| ≤ K := by
  let P := {M : ZMat d // M.det ≠ 0 ∧
    ∀ i j, |lorentz d ((realM M).col i) ((realM M).col j)| ≤ C}
  let G := fun p : P => fun ij : Ix d × Ix d =>
    lorentz d ((realM p.val).col ij.1) ((realM p.val).col ij.2)
  have hf : (range G).Finite := finite_grams (fun p : P => p.val) (fun p => p.property.2)
  let rep := fun i : range G => i.property.choose
  choose c hc hc' using fun i : range G => frame_isotropic v (rep i).property.1
  have : Finite (range G) := hf.to_subtype
  obtain ⟨K,hK⟩ := (finite_range (fun i : range G => ∑ k, |(c i k : ℝ)|)).bddAbove
  refine ⟨max 1 K,lt_max_of_lt_left zero_lt_one,?_⟩
  intro M hm hb
  let p : P := ⟨M,hm,hb⟩
  let i : range G := ⟨G p,mem_range_self _⟩
  have he : G (rep i) = G p := i.property.choose_spec
  have h : ∀ k l, lorentz d ((realM (rep i).val).col k) ((realM (rep i).val).col l) =
      lorentz d ((realM M).col k) ((realM M).col l) := fun k l => congrFun he (k,l)
  exact ⟨c i,hc i,(equal_column_forms h _ _).symm.trans (hc' i),
    (hK (mem_range_self i)).trans (le_max_right _ _)⟩

end SharpDistanceProfilesRationalPointsSpheres
