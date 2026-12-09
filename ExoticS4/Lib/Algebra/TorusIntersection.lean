/-
Intersection numbers of slope classes on a torus, for the curve-counting in the two-intersection
test of paper X, Section 11.5 (X l.7501-7533; blueprint item 9 of `blueprint/notes-D-sec11-15.md`).
-/
module

public import Mathlib

/-!
# Torus intersection numbers

On `H₁(T²; ℤ) ≅ ℤ²` with intersection pairing `(a, b) ↦ a₁ b₂ − a₂ b₁`, the classes
`(2m₁, b₁)` and `(2m₂, b − b₁)` pair to `2(m₂ b₁ − m₁(b − b₁)) = 2(m b₁ − m₁ b)` where
`m = m₁ + m₂`. Shifting `b₁ ↦ b₁ + c` changes this by `2 m₂ c`, which is the sign/count input
used in the two-intersection analysis.
-/

@[expose] public section

namespace ExoticS4.TorusIntersection

/-- The signed intersection pairing on `ℤ²`, the determinant of the two column vectors. -/
def pairing (p q : ℤ × ℤ) : ℤ :=
  p.1 * q.2 - p.2 * q.1

theorem pairing_skew (p q : ℤ × ℤ) : pairing p q = -pairing q p := by
  simp [pairing]; ring

theorem pairing_self (p : ℤ × ℤ) : pairing p p = 0 := by simp [pairing]; ring

theorem pairing_add_left (p₁ p₂ q : ℤ × ℤ) :
    pairing (p₁ + p₂) q = pairing p₁ q + pairing p₂ q := by
  simp [pairing]; ring

theorem pairing_add_right (p q₁ q₂ : ℤ × ℤ) :
    pairing p (q₁ + q₂) = pairing p q₁ + pairing p q₂ := by
  simp [pairing]; ring

/-- **Two-intersection count** (X l.7501-7533): the absolute pairing of `(2m₁, b₁)` and
`(2m₂, b − b₁)` equals `2 |m b₁ − m₁ b|` for `m = m₁ + m₂`. -/
theorem abs_pairing_two_intersection (m₁ m₂ b b₁ : ℤ) :
    |pairing (2 * m₁, b₁) (2 * m₂, b - b₁)| = 2 * |(m₁ + m₂) * b₁ - m₁ * b| := by
  simp only [pairing]
  have h : 2 * m₁ * (b - b₁) - b₁ * (2 * m₂) = 2 * (m₁ * b - (m₁ + m₂) * b₁) := by ring
  rw [h, abs_mul, abs_two, ← neg_sub (m₁ * b) ((m₁ + m₂) * b₁), abs_neg]

/-- The signed pairing after shifting `b₁` by `c`. -/
theorem pairing_two_intersection_shift (m₁ m₂ b b₁ c : ℤ) :
    pairing (2 * m₁, b₁ + c) (2 * m₂, b - (b₁ + c)) =
      2 * (m₁ * b - (m₁ + m₂) * (b₁ + c)) := by
  simp only [pairing]; ring

theorem abs_pairing_two_intersection_shift (m₁ m₂ b b₁ c : ℤ) :
    |pairing (2 * m₁, b₁ + c) (2 * m₂, b - (b₁ + c))| =
      2 * |((m₁ + m₂) * (b₁ + c)) - m₁ * b| := by
  rw [pairing_two_intersection_shift, abs_mul, abs_two]
  congr 1
  rw [abs_sub_comm]

end ExoticS4.TorusIntersection
