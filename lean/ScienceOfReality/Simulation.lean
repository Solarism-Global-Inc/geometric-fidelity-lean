import ScienceOfReality.PathA

/-!
# Discrete time: step rules with exact Value accounting
-/

namespace ScienceOfReality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A covector `α` is a discrete Will for `V` between `x` and `y` if it accounts exactly for the
change in Value over the step. -/
def IsDiscreteWill (V : E → ℝ) (x y : E) (α : Covector E) : Prop := α (y - x) = V y - V x

/-- **Exact discrete bookkeeping.** A step `y = x + h K α` with a discrete Will changes Value by
exactly `h` times the power, for a step of any size. -/
theorem discrete_value_change {V : E → ℝ} {x y : E} {α : Covector E} (hα : IsDiscreteWill V x y α)
    {K : Fidelity E} {h : ℝ} (hstep : y = x + h • K α) : V y - V x = h * power K α := by
  rw [← hα, hstep]
  simp [power]

/-- Pure deflection conserves Value exactly in discrete time. -/
theorem discrete_conservation {V : E → ℝ} {x y : E} {α : Covector E}
    (hα : IsDiscreteWill V x y α) {K : Fidelity E} (hK : IsSkew K) {h : ℝ}
    (hstep : y = x + h • K α) : V y = V x := by
  have h1 := discrete_value_change hα hstep
  rw [(isSkew_iff_power_eq_zero K).1 hK, mul_zero] at h1
  linarith

/-- **Discrete stillness.** With positive Fidelity, a closed chain of `n + 1` steps never moved. -/
theorem discrete_stillness {V : E → ℝ} {x : ℕ → E} {α : ℕ → Covector E} {K : ℕ → Fidelity E}
    {h : ℝ} (hh : 0 < h) (hα : ∀ n, IsDiscreteWill V (x n) (x (n + 1)) (α n))
    (hK : ∀ n, IsPos (K n)) (hstep : ∀ n, x (n + 1) = x n + h • K n (α n)) {n : ℕ}
    (hret : x n = x 0) : ∀ m ≤ n, x m = x 0 := by
  have hmono : Monotone (fun m => V (x m)) := monotone_nat_of_le_succ fun m => by
    have h1 := discrete_value_change (hα m) (hstep m)
    have h2 := mul_nonneg hh.le ((hK m).isNonneg (α m))
    linarith
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have hxm := ih (by omega)
    have h1 := discrete_value_change (hα m) (hstep m)
    have h2 : V (x (m + 1)) ≤ V (x n) := hmono hm
    rw [hret, ← hxm] at h2
    have hα0 : α m = 0 := by
      by_contra hne
      have := mul_pos hh (hK m _ hne)
      linarith
    rw [hstep m, hα0, map_zero, smul_zero, add_zero, hxm]

/-- For a quadratic Value `V x = B x x / 2` the Will at the midpoint is a discrete Will, so the
implicit midpoint rule accounts for Value exactly. -/
theorem midpoint_isDiscreteWill (B : E →L[ℝ] Covector E) (hB : ∀ u v, B u v = B v u) (x y : E) :
    IsDiscreteWill (fun z => B z z / 2) x y (B ((1 / 2 : ℝ) • (x + y))) := by
  have h := hB x y
  simp [IsDiscreteWill]
  linarith

/-- **Euler drift.** For the simplest deflecting system `z' = i z`, the
explicit Euler rule multiplies the conserved quantity `|z|²` by `1 + h²` at every step. -/
theorem euler_drift (h : ℝ) (z : ℕ → ℂ) (hz : ∀ n, z (n + 1) = z n + h * (Complex.I * z n))
    (n : ℕ) : Complex.normSq (z n) = (1 + h ^ 2) ^ n * Complex.normSq (z 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : z (n + 1) = (1 + h * Complex.I) * z n := by rw [hz]; ring
    have e2 : Complex.normSq (1 + h * Complex.I) = 1 + h ^ 2 := by
      simp [Complex.normSq_apply]; ring
    rw [e, map_mul, e2, ih]
    ring

end ScienceOfReality
