/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.ModelMaximum

/-!
# From pointwise errors to covering errors

The reduction keeps the same upper error constant. Its geometric input
is a common bound on the supports of the profiles. The last result obtains
such a bound under the finiteness hypothesis on the orbit set.
-/

@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}

local notation "Sphere" d:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1

theorem covering_attained (v : primitive d) (A : Set (Fin (d+2) → ZMod N)) (L T : ℝ) :
    ∃ x : Sphere d, nearest A L T x = covering A L T := by
  obtain ⟨x,_,hm⟩ := isCompact_univ.exists_isMaxOn
    ⟨⟨direction v,direction_sphere v⟩,mem_univ _⟩ (nearest_continuous A L T).continuousOn
  exact ⟨x,le_antisymm (le_iSup _ x) (iSup_le fun y => hm (mem_univ y))⟩

theorem maximum_error {L T M : ℝ} (hL : 0 ≤ L) (hw : ∃ w, inWindow A L T w)
    (hm : IsGreatest (range (model A L T)) M) :
    M ≤ (covering A L T).toReal ∧
    ∀ E : ℝ, (∀ x, (nearest A L T x).toReal - model A L T x ≤ E) →
      |(covering A L T).toReal - M| ≤ E := by
  obtain ⟨x,hx⟩ := hm.1
  have hl : M ≤ (covering A L T).toReal := by
    rw [← hx]
    exact (sub_nonneg.mp (model_lower hL hw x).2.2).trans
      (ENNReal.toReal_mono (covering_finite hw).ne (le_iSup _ x))
  refine ⟨hl,fun E hE => ?_⟩
  obtain ⟨y,hy⟩ := covering_attained hw.choose A L T
  rw [abs_of_nonneg (sub_nonneg.mpr hl),← hy]
  exact (sub_le_sub_left (hm.2 (mem_range_self y)) _).trans (hE y)

/-- Once there are finitely many orbits, both maxima in the proposed covering
formula exist eventually and uniformly. The model maximum gives a lower
bound on the covering radius. Any pointwise upper error bound transfers. -/
theorem covering_reduction (hd : 1 ≤ d) (hN : 1 ≤ N) (ha : ∃ w, allowed A w)
    (hf : (range (orbit (d := d) N)).Finite) {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    ∀ᶠ T in (atTop : Filter ℝ), ∀ L ∈ Icc 0 (ρ*T),
      ∃ (peak : primitive d → ℝ) (P : ℝ),
        (∀ v, IsGreatest (profile (spectrum A v) (L/T) (inWindow A L T v) '' Ici 0)
          (peak v)) ∧
        IsGreatest (range fun v => peak v / Real.sqrt (height v)) P ∧
        IsGreatest (range (model A L T)) (P / Real.sqrt T) ∧
        P / Real.sqrt T ≤ (covering A L T).toReal ∧
        ∀ E : ℝ, (∀ x, (nearest A L T x).toReal - model A L T x ≤ E) →
          |(covering A L T).toReal - P / Real.sqrt T| ≤ E := by
  obtain ⟨R,hR,hr⟩ := uniform_ray hd hN ha hf hρ
  filter_upwards [windows_nonempty hd hN ha hρ,eventually_ge_atTop (R^2)] with T ht hT
  intro L hL
  have hw := ht.2 L hL.2
  have h (v : primitive d) := hr v (L/T) ⟨div_nonneg hL.1 ht.1.le,(div_le_iff₀ ht.1).mpr hL.2⟩
  choose peak hp using fun v => profile_peak (h v) hR (inWindow A L T v)
  have hb (v : primitive d) : peak v ∈ Icc (1/2) R := by
    refine ⟨(profile_half v (h v) (inWindow A L T v)).trans
      ((hp v).2 ⟨1/2,by norm_num,rfl⟩),?_⟩
    obtain ⟨r,hr₀,he⟩ := (hp v).1
    rw [← he]
    exact profile_bound (h v) hR _ hr₀
  obtain ⟨P,hP⟩ := weighted_maximum ha.choose peak hb
  have hm := model_maximum hd ht.1 hT h hL.1 hw peak P hp hP
  exact ⟨peak,P,hp,hP,hm,maximum_error hL.1 hw hm⟩

end SharpDistanceProfilesRationalPointsSpheres
