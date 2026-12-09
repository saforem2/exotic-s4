/-
Commutator identities for a not-necessarily-commutative ring.
-/
module

public import Mathlib

/-!
# Commutator identities

For `v, w` in a ring and `ad x = fun y => x * y - y * x`,

* `ad (v * w) y = v * (ad w y) + (ad v y) * w`;
* for a unit `u`, `ad (u⁻¹) y = -(u⁻¹ * (u * y - y * u) * u⁻¹)`;
* for `u * u = 1`, `ad u` acts as `2u` on elements with `u * y = -(y * u)` and as `0` on
  elements with `u * y = y * u`.

Paired with `central_of_sq_eq_one_of_ad_locallyNilpotent` in `ExoticS4/Lib/Algebra/Toolkit.lean`.
-/

@[expose] public section

namespace ExoticS4

section Ring

variable {R : Type*} [Ring R]

/-- The adjoint operator `ad x y = x*y - y*x`. -/
def ad (x y : R) : R := x * y - y * x

@[simp] theorem ad_def (x y : R) : ad x y = x * y - y * x := rfl

/-- The commutator of a product (X l.8073): `ad (v*w) = v * ad w + (ad v) * w`,
i.e. multiplication of the inner commutators by the outer factor on its own side. -/
theorem ad_mul (v w y : R) :
    ad (v * w) y = v * ad w y + ad v y * w := by
  simp only [ad_def]
  noncomm_ring

/-- `ad` of a unit inverse (X l.8074): `ad (u⁻¹) = - u⁻¹ * ad u * u⁻¹`. -/
theorem ad_inv (u : Rˣ) (y : R) :
    ad (u.inv : R) y = -((u.inv : R) * (ad (u : R) y) * (u.inv : R)) := by
  have h1 : (u.inv : R) * (u : R) = 1 := u.inv_mul
  have h2 : (u : R) * (u.inv : R) = 1 := u.mul_inv
  have e : (u.inv : R) * (u * y * u.inv) = y * u.inv := by
    calc (u.inv : R) * (u * y * u.inv)
        = ((u.inv : R) * u) * y * u.inv := by noncomm_ring
      _ = y * u.inv := by rw [h1, one_mul]
  have e' : (u.inv : R) * (y * u * u.inv) = u.inv * y := by
    calc (u.inv : R) * (y * u * u.inv)
        = u.inv * (y * ((u : R) * u.inv)) := by
          rw [← mul_assoc y u u.inv]
      _ = u.inv * (y * 1) := by rw [h2]
      _ = u.inv * y := by rw [mul_one]
  have h3 : (u.inv : R) * ((u : R) * y - y * u) * (u.inv : R) =
      (u.inv : R) * (u * y * u.inv) - (u.inv : R) * (y * u * u.inv) := by
    noncomm_ring
  rw [ad_def, ad_def, h3, e, e']
  abel

/-- For `u * u = 1`, `ad u` squares to `y ↦ 2y - 2u*y*u`. -/
theorem ad_sq_of_sq_eq_one {u : R} (hu : u * u = 1) (y : R) :
    ad u (ad u y) = 2 * y - 2 * (u * y * u) := by
  have h1 : u * (u * y) = y := by rw [← mul_assoc, hu, one_mul]
  have h2 : (y * u) * u = y := by rw [mul_assoc, hu, mul_one]
  have h3 : u * (y * u) = u * y * u := by rw [mul_assoc]
  rw [ad_def, ad_def]
  rw [mul_sub, sub_mul]
  rw [h1, h3, h2]
  noncomm_ring

/-- For `u * u = 1`, `ad u` on an element with `u * y = -(y * u)` acts as `2 * (u * y)`. -/
theorem ad_eq_two_mul_left {u : R} {y : R} (hy : u * y = -(y * u)) :
    ad u y = 2 * (u * y) := by
  rw [ad_def, hy]
  noncomm_ring

/-- For `u * u = 1`, `ad u` on an element with `u * y = y * u` vanishes. -/
theorem ad_eq_zero_of_commute {u y : R} (hy : u * y = y * u) : ad u y = 0 := by
  rw [ad_def, hy, sub_self]

end Ring

end ExoticS4
