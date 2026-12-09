/-
Splitting of `R[x]/(x² - τ)` when `τ` is a product `c * c` with `c` a unit, in a commutative
ring with `2` invertible. The two factors are the eigenspaces of the involution induced by `x`.
-/
module

public import Mathlib

open Polynomial

/-!
# The square-root split of `R[x]/(x² - c²)`

If `R` is a commutative ring with `2` invertible and `c ∈ R` is a unit, then `x ↦ (c, -c)`
defines an `R`-algebra isomorphism `R[x]/(x² - c*c) ≃ₐ[R] R × R`.

This is the quadratic form of the sector-idempotent splitting used for commuting involutions.
-/

@[expose] public section

namespace ExoticS4.SquareSplit

variable {R : Type*} [CommRing R] [Invertible (2 : R)] {c : R}

/-- The algebra `R[x]/(x² - c*c)`. -/
abbrev adjoinRoot (c : R) : Type _ :=
  AdjoinRoot (X ^ 2 - C (c ^ 2) : R[X])

/-- The image of `x` in `adjoinRoot c`. -/
noncomputable def root (c : R) : adjoinRoot c := AdjoinRoot.root _

omit [Invertible (2 : R)] in
theorem root_sq (c : R) : root c * root c = algebraMap R (adjoinRoot c) (c ^ 2) := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 - C (c ^ 2) : R[X])
  simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  rw [sub_eq_zero] at h
  have : AdjoinRoot.root (X ^ 2 - C (c ^ 2) : R[X]) ^ 2 =
      algebraMap R (adjoinRoot c) (c ^ 2) := h
  rw [pow_two] at this
  exact this

/-- Evaluation at `c`. -/
noncomputable def evalPlus (c : R) : adjoinRoot c →ₐ[R] R :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R R) c (by
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    exact sub_self _)

/-- Evaluation at `-c`. -/
noncomputable def evalMinus (c : R) : adjoinRoot c →ₐ[R] R :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R R) (-c) (by
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    norm_num [pow_two])

omit [Invertible (2 : R)] in
theorem evalPlus_root (c : R) : evalPlus c (root c) = c :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

omit [Invertible (2 : R)] in
theorem evalMinus_root (c : R) : evalMinus c (root c) = -c :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The joint map `adjoinRoot c → R × R`. -/
noncomputable def evalProd (c : R) : adjoinRoot c →ₐ[R] R × R :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R (R × R)) (c, -c) (by
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero]
    ext <;> simp)

omit [Invertible (2 : R)] in
theorem evalProd_root (c : R) : evalProd c (root c) = (c, -c) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The inverse of the joint evaluation. -/
noncomputable def invProd (c : R) [Invertible c] : R × R → adjoinRoot c :=
  fun p =>
    algebraMap R (adjoinRoot c) (⅟(2 : R) * (p.1 + p.2)) +
      algebraMap R (adjoinRoot c) (⅟(2 : R) * (p.1 - p.2) * ⅟c) * root c

theorem invProd_evalProd (c : R) [Invertible c] (p : R × R) :
    evalProd c (invProd c p) = p := by
  have hroot : evalProd c (root c) = (c, -c) := evalProd_root c
  have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self _
  have h2i : ⅟(2 : R) * 2 = 1 := invOf_mul_self _
  have hc : (⅟c * c) = 1 := invOf_mul_self c
  have hmap : ∀ r : R, evalProd c (algebraMap R (adjoinRoot c) r) = (r, r) := by
    intro r
    show (AdjoinRoot.liftAlgHom (X ^ 2 - C (c ^ 2) : R[X]) (Algebra.ofId R (R × R)) (c, -c) _)
        ((Algebra.ofId R (adjoinRoot c)) r) = (r, r)
    change (AdjoinRoot.liftAlgHom _ (Algebra.ofId R (R × R)) (c, -c) _)
        (AdjoinRoot.of (X ^ 2 - C (c ^ 2) : R[X]) r) = (r, r)
    rw [AdjoinRoot.liftAlgHom_of]
    rfl
  simp only [invProd, map_add, map_mul, map_sub, hmap, hroot]
  ext <;> simp only [Prod.mk_add_mk, Prod.mk_mul_mk, Prod.mk_sub_mk] at *
  · have hc' : ⅟c * c = 1 := invOf_mul_self c
    have h2' : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self _
    have h1 : ⅟(2 : R) * (p.1 + p.2) + ⅟(2 : R) * (p.1 - p.2) = p.1 := by
      have h : (⅟(2 : R)) * ((p.1 + p.2) + (p.1 - p.2)) = p.1 := by
        rw [show (p.1 + p.2) + (p.1 - p.2) = 2 * p.1 by ring]
        rw [← mul_assoc, h2i, one_mul]
      rw [← mul_add]
      exact h
    calc (⅟(2 : R) * (p.1 + p.2) + (⅟(2 : R) * (p.1 - p.2) * ⅟c) * c)
        = ⅟(2 : R) * (p.1 + p.2) + ⅟(2 : R) * (p.1 - p.2) * (⅟c * c) := by ring
      _ = ⅟(2 : R) * (p.1 + p.2) + ⅟(2 : R) * (p.1 - p.2) := by rw [hc', mul_one]
      _ = p.1 := h1
  · have hc' : ⅟c * c = 1 := invOf_mul_self c
    have h2' : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self _
    have h2 : ⅟(2 : R) * (p.1 + p.2) - ⅟(2 : R) * (p.1 - p.2) = p.2 := by
      have h : (⅟(2 : R)) * ((p.1 + p.2) - (p.1 - p.2)) = p.2 := by
        rw [show (p.1 + p.2) - (p.1 - p.2) = 2 * p.2 by ring]
        rw [← mul_assoc, h2i, one_mul]
      rw [← mul_sub]
      exact h
    calc (⅟(2 : R) * (p.1 + p.2) + (⅟(2 : R) * (p.1 - p.2) * ⅟c) * (-c))
        = ⅟(2 : R) * (p.1 + p.2) - ⅟(2 : R) * (p.1 - p.2) * (⅟c * c) := by ring
      _ = ⅟(2 : R) * (p.1 + p.2) - ⅟(2 : R) * (p.1 - p.2) := by rw [hc', mul_one]
      _ = p.2 := h2

end ExoticS4.SquareSplit
