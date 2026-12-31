/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpDistanceProfilesRationalPointsSpheres.AllowedMass
public import SharpDistanceProfilesRationalPointsSpheres.FiniteOrbits

/-!
# The allowed density from invariance under integral shears

Apply the two-leg calculation to orbit representatives with weights
given by the orbit densities.
-/
@[expose] public section
noncomputable section
namespace SharpDistanceProfilesRationalPointsSpheres
open Filter Set MeasureTheory
open scoped ENNReal Classical
variable {d N : ℕ} {A : Set (Fin (d+2) → ZMod N)}


theorem allowed_density {j : ℕ} (hj : 3 ≤ j)
    (h : ∀ i k : Fin 3, i ≠ k → ∀ l r : ℕ, l ≤ j → r ≤ j → ∀ m : ℤ,
      (∑' o : ↥(range (orbit (d := 2) (2^j))),
        density o.val * legIndicator i k l r m o.property.choose) =
      (∑' o : ↥(range (orbit (d := 2) (2^j))),
        density o.val * legIndicator i k l r 0 o.property.choose)) :
    let q : ℝ := 2^(j-2)
    (∑' i : ↥(range (orbit (d := 2) (2^j))),
      if allowed (legClasses j) i.property.choose then density i.val else 0) =
    (∑' i : ↥(range (orbit (d := 2) (2^j))), density i.val) * (1 - 1/q + 1/(2*q^2)) := by
  let : Fintype (↥(range (orbit (d := 2) (2^j)))) :=
    (finite_orbits 2 (show 1 ≤ 2^j from one_le_pow₀ (by decide))).fintype
  let M : (primitive 2 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∑' o : ↥(range (orbit (d := 2) (2^j))),
        density o.val * f o.property.choose
      map_add' := by
        intro f g
        simp only [tsum_fintype,Pi.add_apply,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c f
        simp only [tsum_fintype,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _ }
  simpa [M,mul_ite] using allowed_mass M h hj

end SharpDistanceProfilesRationalPointsSpheres
