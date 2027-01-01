import Mathlib

/-! Environment check only: confirms that Lean and Mathlib verify proofs. -/

namespace ScienceOfReality.EnvironmentCheck

/-- The sum of two even integers is even. -/
theorem even_add_even (a b : ℤ) (ha : Even a) (hb : Even b) : Even (a + b) := by
  obtain ⟨m, rfl⟩ := ha
  obtain ⟨n, rfl⟩ := hb
  exact ⟨m + n, by ring⟩

/-- Uses Mathlib's real numbers and automation. -/
theorem two_mul_le_sq_add_sq (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

end ScienceOfReality.EnvironmentCheck
