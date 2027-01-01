import Mathlib

/-!
# Core definitions

`E` is the space of Information states (a real normed space; a local chart of a manifold).

* **Will** is a covector field `ω : E → Covector E`: a rating of every direction of change.
* **Fidelity** is a linear operator `Covector E → E` turning Will into realized change.
* **Work** is Will accumulated along the path actually taken.
* **Value** is a potential `V` whose differential is the Will.
-/

namespace ScienceOfReality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A covector: a linear rating of directions of change. -/
abbrev Covector (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ

/-- A Fidelity operator at one state: it turns Will into realized change. -/
abbrev Fidelity (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := Covector E →L[ℝ] E

/-- Rate of Work when the Will `α` acts through the Fidelity `K`. -/
def power (K : Fidelity E) (α : Covector E) : ℝ := α (K α)

/-- Symmetric Fidelity. -/
def IsSymm (K : Fidelity E) : Prop := ∀ α β : Covector E, α (K β) = β (K α)

/-- Antisymmetric (purely deflecting) Fidelity. -/
def IsSkew (K : Fidelity E) : Prop := ∀ α β : Covector E, α (K β) = -β (K α)

/-- Every nonzero Will does strictly positive Work. Symmetry is *not* assumed. -/
def IsPos (K : Fidelity E) : Prop := ∀ α : Covector E, α ≠ 0 → 0 < power K α

/-- No Will does negative Work. -/
def IsNonneg (K : Fidelity E) : Prop := ∀ α : Covector E, 0 ≤ power K α

theorem IsPos.isNonneg {K : Fidelity E} (h : IsPos K) : IsNonneg K := by
  intro α
  by_cases hα : α = 0
  · simp [power, hα]
  · exact (h α hα).le

/-- The law of motion `dI/dt = K(I) ω(I)`. -/
def FollowsLaw (K : E → Fidelity E) (ω : E → Covector E) (x : ℝ → E) : Prop :=
  ∀ t, HasDerivAt x (K (x t) (ω (x t))) t

/-- `V` is a Value for the Will `ω`: the Will is the differential of `V`. -/
def HasValue (ω : E → Covector E) (V : E → ℝ) : Prop := ∀ x, HasFDerivAt V (ω x) x

/-- Work of the Will `ω` along the path `x` between times `a` and `b`. -/
noncomputable def work (ω : E → Covector E) (x : ℝ → E) (a b : ℝ) : ℝ :=
  ∫ t in a..b, ω (x t) (deriv x t)

end ScienceOfReality
