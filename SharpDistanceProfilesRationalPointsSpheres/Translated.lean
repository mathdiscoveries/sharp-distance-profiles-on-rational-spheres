/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.OrbitCounts

/-!
# Caps for an arbitrary Lorentz image of the cone

The normalized spatial parts give sphere points. Separation follows
from preservation of the integral pairing of the original vectors.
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

local notation "Q" d:max N:max => Quotient (cosetRel d N)
local notation "π₀" d:max N:max => Quotient.mk (cosetRel d N)

local notation "trn" i:max => Fin.castSucc (Fin.castSucc i)
local notation "Vec" d:max => (Ix d → ℝ)
local notation "u₊" d:max => ((e₀ d) + Pi.single (axis d) 1 : Vec d)
local notation "u₋" d:max => ((e₀ d) - Pi.single (axis d) 1 : Vec d)
local notation "Space" d:max => EuclideanSpace ℝ (Fin (d+1))
local notation "Sphere" d:max => Metric.sphere (0 : Space d) 1
local notation "htg" g:max v:max => rayImage g v (last d)
local notation "dirg" g:max v:max => (WithLp.toLp 2 (fun i : Fin (d+1) => rayImage g v (Fin.castSucc i) / htg g v) : Space d)
local notation "cnt" N:max v:max g:max T:max => ((Set.ncard (Set.ofPred fun w => w ∈ orbit N v ∧ htg g w ≤ T) : ℝ) / T^d)


theorem translated_finite (g : G d) (T : ℝ) :
    {v : primitive d | htg g v ≤ T}.Finite := by
  obtain ⟨s,hs⟩ := ray_list g T
  exact s.finite_toSet.subset fun v hv => hs.self_of_nhds v hv

theorem translated_sphere (g : G d) (v : primitive d) :
    dirg g v ∈ Metric.sphere (0 : Space d) 1 := by
  rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one]
  obtain ⟨hp,h⟩ := ray_future g v
  simp only [lorentz,← sq,sub_eq_zero] at h
  simp only [mem_ofPred_eq, div_pow, ← Finset.sum_div,
    ← h, div_self (pow_ne_zero 2 hp.ne'), one_pow]

theorem translated_cross (g : G d) (x : Sphere d) (v : primitive d) :
    (∑ i : Fin (d+1), rayImage g v i.castSucc * x.val i) =
    htg g v * (1 - dist x.val (dirg g v) ^ 2 / 2) := by
  have hv := (ray_future g v).1
  have hu : ∑ i, (dirg g v) i ^ 2 = 1 := unit_sum ⟨_,translated_sphere g v⟩
  have cross : (∑ i, (dirg g v) i * x.val i) =
      (∑ i : Fin (d+1), rayImage g v i.castSucc * x.val i) / htg g v := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
  rw [dist_comm,dist_eq_norm,EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.sub_apply,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    hu,unit_sum x,mul_assoc,← Finset.mul_sum,cross]
  field_simp
  ring

theorem translated_spacing (g : G d) {X : ℝ} {v w : primitive d} (hv : htg g v ≤ X)
    (hw : htg g w ≤ X) (hne : v ≠ w) : 1 ≤ X * dist (dirg g v) (dirg g w) := by
  have hX := (ray_future g v).1.trans_le hv
  have hp : (1:ℝ) ≤ pairing v w := by
    exact_mod_cast (show (1:ℤ) ≤ pairing v w from positive_pairing hne)
  have hh : htg g v * htg g w ≤ X^2 :=
    (mul_le_mul hv hw (ray_future g w).1.le hX.le).trans_eq (sq X).symm
  have e : lorentz d (rayImage g v) (rayImage g w) = (pairing v w : ℝ) :=
    (g.property.2.1 _ _).trans (pairing_cast v w)
  have c := translated_cross g ⟨_,translated_sphere g v⟩ w
  change (∑ i : Fin (d+1), rayImage g w i.castSucc *
    (rayImage g v i.castSucc / htg g v)) = htg g w * (1 - dist (dirg g v) (dirg g w) ^ 2 / 2) at c
  simp_rw [← mul_div_assoc,mul_comm (rayImage g w _),← Finset.sum_div] at c
  rw [div_eq_iff (ray_future g v).1.ne'] at c
  rw [lorentz,c] at e
  have hs := mul_le_mul_of_nonneg_right hh (sq_nonneg (dist (dirg g v) (dirg g w)))
  have hsq : 1 ≤ (X * dist (dirg g v) (dirg g w))^2 := by rw [mul_pow]; linarith
  nlinarith [mul_nonneg hX.le (dist_nonneg (x := dirg g v) (y := dirg g w))]

end SharpDistanceProfilesRationalPointsSpheres
