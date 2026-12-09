/-
Vanishing above a degree for a locally nilpotent degree-raising operator.
-/
module

public import Mathlib

/-!
# Vanishing above a degree

Let `M` be an `R`-module with a family of submodules `deg h` (`h : ℤ`) and a linear map
`op : M →ₗ[R] M` that sends `deg h` into `deg (h + d)` for a fixed positive shift `d`. If
`op` is locally nilpotent and has no kernel in any degree `h > h₀`, then `deg h = ⊥` for
every `h > h₀`.

Only one grading is used; a second grading is irrelevant to the argument.
-/

@[expose] public section

namespace ExoticS4

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- A module with an integer-graded filtration `deg` and a degree-raising linear map `op`. -/
structure DegreeRaisingOp (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] (d : ℕ) where
  /-- The degree-`h` part. -/
  deg : ℤ → Submodule R M
  /-- The operator. -/
  op : M →ₗ[R] M
  /-- `op` raises the degree by `d`. -/
  map_mem : ∀ {h : ℤ} {x : M}, x ∈ deg h → op x ∈ deg (h + d)

namespace DegreeRaisingOp

variable {d : ℕ} {M : Type*} [AddCommGroup M] [Module R M] (L : DegreeRaisingOp R M d)

/-- Iterating `op` raises the degree by `n * d`. -/
theorem pow_mem {h : ℤ} {x : M} (hx : x ∈ L.deg h) (n : ℕ) :
    (L.op ^ n) x ∈ L.deg (h + n * d) := by
  induction n generalizing h with
  | zero => simpa using hx
  | succ n ih =>
    have hstep := L.map_mem (ih hx)
    have hadd : h + (n : ℤ) * d + d = h + ((n + 1 : ℕ) : ℤ) * d := by
      push_cast
      ring
    simpa [pow_succ', hadd] using hstep

/-- If `op` is injective on every degree `h > h₀`, it has no kernel there. Stated as: any
element of degree `h > h₀` killed by `op` vanishes. -/
theorem eq_zero_of_mem_of_op_eq_zero {h₀ : ℤ}
    (hinj : ∀ h : ℤ, h₀ < h → ∀ y : M, y ∈ L.deg h → L.op y = 0 → y = 0)
    {h : ℤ} (hh : h₀ < h) {x : M} (hx : x ∈ L.deg h) (hx0 : L.op x = 0) : x = 0 :=
  hinj h hh x hx hx0

/-- With `d > 0`, local nilpotence of `op` and no kernel of `op` in degrees `h > h₀`
force every degree `h > h₀` to vanish. -/
theorem deg_eq_bot_of_locallyNilpotent {h₀ : ℤ} (hd : 0 < d)
    (hinj : ∀ h : ℤ, h₀ < h → ∀ y : M, y ∈ L.deg h → L.op y = 0 → y = 0)
    (hnil : ∀ x : M, ∃ n : ℕ, (L.op ^ n) x = 0) :
    ∀ h : ℤ, h₀ < h → L.deg h = ⊥ := by
  have key : ∀ (n : ℕ) (h : ℤ), h₀ < h → ∀ x ∈ L.deg h, (L.op ^ n) x = 0 → x = 0 := by
    intro n
    induction n with
    | zero =>
      intro h _ x hx h0
      simpa using h0
    | succ n ih =>
      intro h hh x hx h0
      have hx' : (L.op ^ n) (L.op x) = 0 := by
        simpa [pow_succ] using h0
      have hy : L.op x ∈ L.deg (h + d) := L.map_mem hx
      have hh' : h₀ < h + d := by
        have : (0 : ℤ) < d := by exact_mod_cast hd
        linarith
      have hy0 : (L.op) x = 0 := ih (h + d) hh' (L.op x) hy hx'
      exact hinj h hh x hx hy0
  intro h hh
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := hnil x
    rw [Submodule.mem_bot]
    exact key n h hh x hx hn
  · intro hx
    rw [Submodule.mem_bot] at hx
    exact hx ▸ Submodule.zero_mem _

end DegreeRaisingOp

end ExoticS4
