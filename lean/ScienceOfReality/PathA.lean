import ScienceOfReality.Core

/-!
# Path A: Will as covector field, Fidelity as operator
-/

namespace ScienceOfReality

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : E → Fidelity E} {ω : E → Covector E} {V : E → ℝ} {x : ℝ → E}

/-- A Fidelity never does Work, whatever the Will, exactly when it is antisymmetric. -/
theorem isSkew_iff_power_eq_zero (K : Fidelity E) : IsSkew K ↔ ∀ α, power K α = 0 := by
  constructor
  · intro h α
    have := h α α
    unfold power
    linarith
  · intro h α β
    have h1 := h (α + β)
    have h2 := h α
    have h3 := h β
    simp [power] at h1 h2 h3
    linarith

/-- An antisymmetric part is invisible to Work. -/
theorem power_add_skew (S J : Fidelity E) (hJ : IsSkew J) (α : Covector E) :
    power (S + J) α = power S α := by
  have h : α (J α) = 0 := (isSkew_iff_power_eq_zero J).1 hJ α
  simp [power, h]

/-- Along the law of motion, Value changes exactly at the rate at which Work is done. -/
theorem value_hasDerivAt (hV : HasValue ω V) (hx : FollowsLaw K ω x) (t : ℝ) :
    HasDerivAt (fun s => V (x s)) (power (K (x t)) (ω (x t))) t :=
  (hV (x t)).comp_hasDerivAt t (hx t)

/-- Value never decreases under nonnegative Fidelity. -/
theorem value_monotone (hV : HasValue ω V) (hK : ∀ y, IsNonneg (K y)) (hx : FollowsLaw K ω x) :
    Monotone (fun s => V (x s)) :=
  monotone_of_deriv_nonneg (fun t => (value_hasDerivAt hV hx t).differentiableAt)
    (fun t => by rw [(value_hasDerivAt hV hx t).deriv]; exact hK _ _)

/-- Under purely antisymmetric Fidelity, Value is exactly conserved. -/
theorem value_conserved (hV : HasValue ω V) (hK : ∀ y, IsSkew (K y)) (hx : FollowsLaw K ω x)
    (s t : ℝ) : V (x s) = V (x t) :=
  is_const_of_deriv_eq_zero (fun t => (value_hasDerivAt hV hx t).differentiableAt)
    (fun t => by
      rw [(value_hasDerivAt hV hx t).deriv]
      exact (isSkew_iff_power_eq_zero _).1 (hK _) _) s t

/-- **Value-Work theorem.** If Will is a Value gradient plus a remainder `ρ`, then Work along any
path is the gain in Value plus the Work of the remainder. -/
theorem work_eq_value_add_circulation {ρ : E → Covector E} (hV : HasValue (fun y => ω y - ρ y) V)
    {a b : ℝ} (hx : Differentiable ℝ x)
    (hω : IntervalIntegrable (fun t => ω (x t) (deriv x t)) volume a b)
    (hρ : IntervalIntegrable (fun t => ρ (x t) (deriv x t)) volume a b) :
    work ω x a b = (V (x b) - V (x a)) + work ρ x a b := by
  have key : ∫ t in a..b, (ω (x t) (deriv x t) - ρ (x t) (deriv x t)) = V (x b) - V (x a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => V (x t))
      (fun t _ => ?_) (hω.sub hρ)
    exact (hV (x t)).comp_hasDerivAt t (hx t).hasDerivAt
  rw [intervalIntegral.integral_sub hω hρ] at key
  unfold work
  linarith

/-- On a closed path, all Work comes from the part of Will that no Value can explain. -/
theorem work_closed_eq_circulation {ρ : E → Covector E}
    (hV : HasValue (fun y => ω y - ρ y) V) {a b : ℝ} (hx : Differentiable ℝ x)
    (hω : IntervalIntegrable (fun t => ω (x t) (deriv x t)) volume a b)
    (hρ : IntervalIntegrable (fun t => ρ (x t) (deriv x t)) volume a b) (hab : x a = x b) :
    work ω x a b = work ρ x a b := by
  rw [work_eq_value_add_circulation hV hx hω hρ, hab]
  ring

/-- If a Value-driven history returns to an earlier state, no Work was done at any moment. -/
theorem power_eq_zero_of_return (hV : HasValue ω V) (hK : ∀ y, IsNonneg (K y))
    (hx : FollowsLaw K ω x) {a b : ℝ} (hret : x a = x b) :
    ∀ t ∈ Set.Ico a b, power (K (x t)) (ω (x t)) = 0 := by
  intro t ht
  have hmono := value_monotone hV hK hx
  have hconst : ∀ s ∈ Set.Icc a b, V (x s) = V (x a) := by
    intro s hs
    have h1 : V (x s) ≤ V (x b) := hmono hs.2
    have h2 : V (x a) ≤ V (x s) := hmono hs.1
    rw [← hret] at h1
    exact le_antisymm h1 h2
  have hd := (value_hasDerivAt hV hx t).hasDerivWithinAt (s := Set.Ici t)
  have hc : HasDerivWithinAt (fun s => V (x s)) 0 (Set.Ici t) t := by
    refine (hasDerivWithinAt_const t (Set.Ici t) (V (x a))).congr_of_eventuallyEq ?_
      (hconst t ⟨ht.1, ht.2.le⟩)
    filter_upwards [Icc_mem_nhdsGE ht.2] with s hs
    exact hconst s ⟨ht.1.trans hs.1, hs.2⟩
  exact (uniqueDiffWithinAt_Ici t).eq_deriv _ hd hc

/-- **Stillness theorem.** If a single Value generates all Will and Fidelity is positive, then a
history that ever returns to an earlier state never moved in between. Antisymmetric deflection
does not help: `K` need not be symmetric. -/
theorem stillness (hV : HasValue ω V) (hK : ∀ y, IsPos (K y)) (hx : FollowsLaw K ω x)
    {a b : ℝ} (hret : x a = x b) : ∀ t ∈ Set.Icc a b, x t = x a := by
  have hzero : ∀ t ∈ Set.Ico a b, ω (x t) = 0 := by
    intro t ht
    by_contra hne
    exact (hK (x t) _ hne).ne'
      (power_eq_zero_of_return hV (fun y => (hK y).isNonneg) hx hret t ht)
  refine constant_of_has_deriv_right_zero
    (fun t _ => (hx t).continuousAt.continuousWithinAt) (fun t ht => ?_)
  have h := (hx t).hasDerivWithinAt (s := Set.Ici t)
  rwa [hzero t ht, map_zero] at h

/-- **Cycle theorem.** Under positive Fidelity, a system with even one nonconstant cycle
has a Will that no single Value can generate. -/
theorem no_value_of_cycle (hK : ∀ y, IsPos (K y)) (hx : FollowsLaw K ω x) {a b : ℝ}
    (hret : x a = x b) (hmove : ∃ t ∈ Set.Icc a b, x t ≠ x a) : ¬ ∃ V, HasValue ω V := by
  rintro ⟨V, hV⟩
  obtain ⟨t, ht, hne⟩ := hmove
  exact hne (stillness hV hK hx hret t ht)

end ScienceOfReality
