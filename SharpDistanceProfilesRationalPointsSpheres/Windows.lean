/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.Profiles
public import SharpDistanceProfilesRationalPointsSpheres.Lower

/-!
# Existence of window points

The height along a shear orbit itself has quadratic growth. This gives
a single threshold for nonemptiness over all lower endpoints up to ρT.
Continuity and compactness handle finite-time moment integrability.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Sphere" d:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1

theorem height_quadratic (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w) :
    ∃ a b c : ℕ, 0 < a ∧ ∀ n : ℕ, 0 < n →
      a*n^2 + b*n + c ∈ {k : ℕ | ∃ w, allowed A w ∧ height w = k} := by
  obtain ⟨w,hw⟩ := ha
  obtain ⟨i,j,s,hij,hs,hr,_⟩ := common_pole hd w w
  let r := w.val (Fin.last (d+1)) - s * w.val i.castSucc
  let l := 2 * w.val j.castSucc
  obtain ⟨m,hm,hm',hl⟩ : ∃ m : ℤ, (m : ZMod N) = 0 ∧ m ≠ 0 ∧ 0 ≤ l*m := by
    have hn : (0 : ℤ) < N := by omega
    by_cases h : 0 ≤ l
    · exact ⟨N,by simp,hn.ne',mul_nonneg h hn.le⟩
    · exact ⟨-(N : ℤ),by simp,neg_ne_zero.mpr hn.ne',
        mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h) (by omega)⟩
  have ha' : 0 < 2*r*m^2 := mul_pos (mul_pos (by decide) hr) (sq_pos_of_ne_zero hm')
  refine ⟨(2*r*m^2).toNat, (l*m).toNat, (w.val (Fin.last (d+1))).toNat, by omega, ?_⟩
  intro n _
  let t := m*n
  let z := 2*t*w.val j.castSucc + 2*t^2*r
  let u : primitive d :=
    ⟨Fin.snoc (α := fun _ => ℤ) (moved w i j (s*z) (2*t*r)) (w.val (Fin.last (d+1)) + z),
      shear_primitive w hij hs hr t⟩
  refine ⟨u,?_,?_⟩
  · have e : (fun k => (u.val k : ZMod N)) = fun k => (w.val k : ZMod N) := by
      funext k
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simp [u,z,t,hm]
      · simp [u,moved,z,t,hm,apply_ite (Int.cast : ℤ → ZMod N)]
    unfold allowed
    rw [e]
    exact hw
  · have he : w.val (Fin.last (d+1)) + z =
        (((2*r*m^2).toNat*n^2 + (l*m).toNat*n + (w.val (Fin.last (d+1))).toNat : ℕ) : ℤ) := by
      push_cast
      rw [Int.toNat_of_nonneg ha'.le, Int.toNat_of_nonneg hl, Int.toNat_of_nonneg w.property.1.le]
      dsimp [l,z,t]
      ring
    simp only [height,u,Fin.snoc_last,he,Int.cast_natCast]

theorem windows_nonempty (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    ∀ᶠ T in (atTop : Filter ℝ), 0 < T ∧ ∀ L ≤ ρ*T, ∃ w, inWindow A L T w := by
  obtain ⟨X,_,h⟩ := quadratic_window hρ (height_quadratic hd hN ha)
  filter_upwards [eventually_ge_atTop X,eventually_gt_atTop (0 : ℝ)] with T hT ht
  obtain ⟨k,⟨w,hw,hk⟩,hl,hu⟩ := h T hT
  exact ⟨ht,fun _ hL => ⟨w,hw,hk.symm ▸ hL.trans hl,hk.symm ▸ hu⟩⟩

theorem covering_finite {L T : ℝ} (h : ∃ w, inWindow A L T w) :
    covering A L T < ∞ := by
  obtain ⟨w,hw⟩ := h
  refine lt_of_le_of_lt (b := ENNReal.ofReal 2) (iSup_le fun x => ?_) ENNReal.ofReal_lt_top
  have hm : direction w ∈ direction '' {v | inWindow A L T v} := ⟨w,hw,rfl⟩
  refine (Metric.infEDist_le_edist_of_mem hm).trans ?_
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have hv := Metric.mem_sphere.mp (direction_sphere w)
  have hx := Metric.mem_sphere.mp x.property
  exact (dist_triangle_right _ _ 0).trans (by rw [hx,hv]; norm_num)

theorem nearest_continuous (A : Set (Fin (d+2) → ZMod N)) (L T : ℝ) :
    Continuous (nearest A L T) :=
  Metric.continuous_infEDist.comp continuous_subtype_val

theorem window_moments (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) :
    ∀ᶠ T in (atTop : Filter ℝ), (∀ x : Sphere d, nearest A (α*T) T x < ∞) ∧
      Measurable (nearest A (α*T) T) ∧
      ∀ p : ℝ, 0 < p → Integrable
        (fun x => (T * (nearest A (α*T) T x).toReal) ^ p) (sigma d) := by
  filter_upwards [windows_nonempty hd hN ha hα] with T h
  have hc := covering_finite (h.2 _ le_rfl)
  refine ⟨fun x => (le_iSup (nearest A (α*T) T) x).trans_lt hc,
    (nearest_continuous _ _ _).measurable,?_⟩
  intro p hp
  have := sigma_probability d
  have hf : Continuous (fun x => (nearest A (α*T) T x).toReal) :=
    (Metric.continuous_infDist_pt _).comp continuous_subtype_val
  exact ((continuous_const.mul hf).rpow_const fun _ => Or.inr hp.le).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end SharpDistanceProfilesRationalPointsSpheres
