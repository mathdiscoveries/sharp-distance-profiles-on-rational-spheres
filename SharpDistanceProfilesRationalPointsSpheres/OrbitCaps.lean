/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.CapAlternative
public import SharpDistanceProfilesRationalPointsSpheres.CapSum

/-!
# Small exceptional sets for orbit approximation

Take the cap constant small on the first exceptional set, and
reduce the height cutoff on the second by the squared ratio of the
two cap constants.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1
open scoped Topology

theorem small_parameter (hd : 1 ≤ d) :
    ∃ a : ℝ, 0 < a ∧ (d+2 : ℝ)*a < 1 ∧ a < 1 ∧
      2 * (5^(d+1) * 2^d) * (2^(d+1)*(3*a)^d) < 1/4 := by
  let f := fun a : ℝ => 2 * (5^(d+1) * 2^d) * (2^(d+1)*(3*a)^d)
  have hc : Continuous f := by unfold f; fun_prop
  have he : f 0 < 1/4 := by simp [f,zero_pow (show d ≠ 0 by omega)]
  have hl : ∀ᶠ a in 𝓝[>] (0:ℝ), (d+2 : ℝ)*a < 1 :=
    ((continuous_const.mul continuous_id).continuousWithinAt.tendsto.eventually
      (gt_mem_nhds (show (d+2 : ℝ)*0 < 1 by simp)))
  exact (eventually_mem_nhdsWithin.and (hl.and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)).and
     (hc.continuousWithinAt.tendsto.eventually (gt_mem_nhds he))))).exists

theorem small_caps (hd : 1 ≤ d) {a B T : ℝ} (ha : 0 < a) (hB : 0 < B) (hT : 0 < T)
    (h : 2 * (5^(d+1) * 2^d) * (2^(d+1)*(3*a)^d) < 1/4) :
    (sigma d).real {x : Sphere d | ∃ v : primitive d, Real.sqrt (height v) ≤
      a/B*Real.sqrt T ∧ dist x.val (direction v) < 3*B/Real.sqrt (height v*T)} < 1/4 := by
  have hs : 0 < Real.sqrt T := by positivity
  refine lt_of_le_of_lt (union_caps hd (show 0 ≤ a/B*Real.sqrt T by positivity)
    (show 0 < 3*B by positivity) hT _ (fun _ hx => hx)) ?_
  rw [show ∀ y z : ℝ, 2 * (5^(d+1) * 2^d) * y^d * (2^(d+1)*z^d) =
    2 * (5^(d+1) * 2^d) * (2^(d+1)*(y*z)^d) from fun y z => by rw [mul_pow]; ring,
    show a/B*Real.sqrt T * (3*B/Real.sqrt T) = 3*a by field_simp]
  exact h

theorem orbit_caps (hd : 1 ≤ d) (hN : 1 ≤ N) (u : primitive d) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ T in (atTop : Filter ℝ), 1/2 ≤
      (sigma d).real {x : Sphere d | ∃ v ∈ orbit N u, height v ≤ T ∧
        dist x.val (direction v) < D/T} := by
  obtain ⟨a,ha,ha',ha1,h⟩ := small_parameter hd
  obtain ⟨C,hC,hc⟩ := cap_alternative hN u ha ha' ha1
  let D := 3*C/(a/C)
  refine ⟨D,by unfold D; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*C)] with T hT
  have ht : 0 < T := by linarith
  let U := T/C
  have hu : 2 ≤ U := (le_div_iff₀ hC).mpr hT
  have hup : 0 < U := by linarith
  let E := fun B X : ℝ => {x : Sphere d | ∃ v : primitive d, Real.sqrt (height v) ≤
      a/B*Real.sqrt X ∧ dist x.val (direction v) < 3*B/Real.sqrt (height v*X)}
  let F := {x : Sphere d | ∃ v ∈ orbit N u, height v ≤ T ∧
        dist x.val (direction v) < D/T}
  have hcov : E a (a*U) ∪ E C T ∪ F = univ := by
    refine eq_univ_of_forall fun x => ?_
    rcases hc U hu x with ⟨v,hv,hr⟩|⟨v,hi,hv,hr⟩
    · exact Or.inl (Or.inl ⟨v,by rw [div_self ha.ne',one_mul]; exact Real.sqrt_le_sqrt hv,hr⟩)
    rw [show C*U = T from mul_div_cancel₀ _ hC.ne'] at hv hr
    by_cases hl : Real.sqrt (height v) ≤ a/C*Real.sqrt T
    · exact Or.inl (Or.inr ⟨v,hl,hr⟩)
    refine Or.inr ⟨v,hi,hv,hr.trans_le ?_⟩
    unfold D
    rw [← div_mul_eq_div_div,Real.sqrt_mul (ht_pos v).le]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    convert mul_le_mul_of_nonneg_right (le_of_not_ge hl) (Real.sqrt_nonneg T) using 1
    rw [mul_assoc,Real.mul_self_sqrt ht.le]
  let := sigma_probability d
  have hu1 : (sigma d).real (E a (a*U) ∪ E C T ∪ F) = 1 := by simp [hcov]
  have hle := (measureReal_union_le (μ := sigma d) (E a (a*U) ∪ E C T) F).trans
    (add_le_add (measureReal_union_le _ _) le_rfl)
  have h1 : (sigma d).real (E a (a*U)) < 1/4 := small_caps hd ha ha (by positivity) h
  have h2 : (sigma d).real (E C T) < 1/4 := small_caps hd ha hC ht h
  change 1/2 ≤ (sigma d).real F
  linarith

end SharpDistanceProfilesRationalPointsSpheres
