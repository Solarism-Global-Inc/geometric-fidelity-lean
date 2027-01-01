import ScienceOfReality.PathA
import ScienceOfReality.PathB

/-!
# Path C: correspondence between the two architectures, and its exact limits

A single transformation is an *event* `(ω, v)`: a Will and a realized change. Its Work rate is
`ω v`. The sign of that one number decides which architecture can describe the event.
-/

namespace ScienceOfReality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Dictionary -/

theorem Metric.raise_isSymm (g : Metric E) : IsSymm g.raise := by
  intro α β
  have h := g.symm' (g.raise α) (g.raise β)
  simpa using h

theorem Metric.raise_isPos (g : Metric E) : IsPos g.raise := by
  intro α hα
  have hne : g.raise α ≠ 0 := by
    intro h
    apply hα
    rw [← g.lower_raise α, h, map_zero]
  simpa [power] using g.pos' _ hne

/-- **Dictionary.** Raising the covector Will `α` to the vector Will `w`, metric Work `g(w, v)` in
Path B equals covector Work `α v` in Path A, for every realized change `v`. -/
theorem work_dictionary (g : Metric E) (α : Covector E) (v : E) :
    g.lower (g.raise α) v = α v := by simp

/-- Conversely, an invertible symmetric positive Fidelity is the inverse of a metric. -/
noncomputable def Metric.ofFidelity (K : Covector E ≃L[ℝ] E) (hs : IsSymm (K : Fidelity E))
    (hp : IsPos (K : Fidelity E)) : Metric E where
  lower := K.symm
  symm' u v := by
    have h := hs (K.symm u) (K.symm v)
    simpa using h
  pos' u hu := by
    have hne : K.symm u ≠ 0 := by simpa using hu
    simpa [power] using hp _ hne

/-! ## The absorbing construction -/

/-- Evaluation of covectors at a direction. -/
noncomputable def ev (v : E) : Covector E →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v

@[simp] theorem ev_apply (v : E) (α : Covector E) : ev v α = α v := rfl

theorem ev_isBoundedLinearMap : IsBoundedLinearMap ℝ (fun v : E => ev v) where
  map_add u v := by ext α; simp
  map_smul c v := by ext α; simp
  bound := ⟨1, one_pos, fun v => by
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun α => ?_
    rw [ev_apply, mul_comm]
    exact α.le_opNorm v⟩

/-- Given a reference Fidelity `G`, build a Fidelity carrying the Will `ω` to the change `v`. -/
noncomputable def absorb (G : Fidelity E) (ω : Covector E) (v : E) : Fidelity E :=
  ((ContinuousLinearMap.id ℝ E - ω.smulRight ((ω v)⁻¹ • v)).comp
    (G.comp (ContinuousLinearMap.id ℝ (Covector E) - (ev v).smulRight ((ω v)⁻¹ • ω))))
  + (ev v).smulRight ((ω v)⁻¹ • v)

theorem absorb_pairing (G : Fidelity E) (ω : Covector E) (v : E) (α β : Covector E) :
    α (absorb G ω v β) =
      (α - (α v * (ω v)⁻¹) • ω) (G (β - (β v * (ω v)⁻¹) • ω)) + (ω v)⁻¹ * (α v * β v) := by
  simp [absorb, smul_smul]
  ring

theorem absorb_apply (G : Fidelity E) {ω : Covector E} {v : E} (h : ω v ≠ 0) :
    absorb G ω v ω = v := by
  simp [absorb, smul_smul, h]

theorem absorb_isSymm {G : Fidelity E} (hG : IsSymm G) (ω : Covector E) (v : E) :
    IsSymm (absorb G ω v) := by
  intro α β
  rw [absorb_pairing, absorb_pairing, hG]
  ring

theorem absorb_isPos {G : Fidelity E} (hG : IsPos G) {ω : Covector E} {v : E} (h : 0 < ω v) :
    IsPos (absorb G ω v) := by
  intro α hα
  unfold power
  rw [absorb_pairing]
  by_cases hv : α v = 0
  · have := hG α hα
    simpa [hv, power] using this
  · have h1 := hG.isNonneg (α - (α v * (ω v)⁻¹) • ω)
    have h2 : 0 < (ω v)⁻¹ * (α v * α v) := mul_pos (inv_pos.2 h) (mul_self_pos.2 hv)
    unfold power at h1
    linarith

/-! ## The event trichotomy -/

/-- An event with nonzero Will is explained by a symmetric positive Fidelity iff it does
positive Work. -/
theorem metric_event_iff {G : Fidelity E} (hGs : IsSymm G) (hGp : IsPos G) {ω : Covector E}
    (hω : ω ≠ 0) (v : E) : (∃ K : Fidelity E, IsSymm K ∧ IsPos K ∧ K ω = v) ↔ 0 < ω v := by
  constructor
  · rintro ⟨K, -, hp, rfl⟩
    exact hp ω hω
  · intro h
    exact ⟨absorb G ω v, absorb_isSymm hGs ω v, absorb_isPos hGp h, absorb_apply G h.ne'⟩

/-- An event with nonzero Will is explained by pure deflection iff it does zero Work. -/
theorem skew_event_iff {ω : Covector E} (hω : ω ≠ 0) (v : E) :
    (∃ K : Fidelity E, IsSkew K ∧ K ω = v) ↔ ω v = 0 := by
  constructor
  · rintro ⟨K, hs, rfl⟩
    exact (isSkew_iff_power_eq_zero K).1 hs ω
  · intro h
    obtain ⟨u, hu⟩ : ∃ u, ω u ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hω (ContinuousLinearMap.ext hc)
    refine ⟨(ev ((ω u)⁻¹ • u)).smulRight v - (ev v).smulRight ((ω u)⁻¹ • u), ?_, ?_⟩
    · intro α β
      simp
      ring
    · simp [h, hu]

/-- **Event trichotomy.** Every event with nonzero Will is of exactly one kind, decided by the
sign of its Work: metric (Path B), pure deflection, or anti-metric (the change opposes the Will). -/
theorem event_trichotomy {G : Fidelity E} (hGs : IsSymm G) (hGp : IsPos G) {ω : Covector E}
    (hω : ω ≠ 0) (v : E) :
    ((0 < ω v) ∧ ∃ K : Fidelity E, IsSymm K ∧ IsPos K ∧ K ω = v) ∨
    ((ω v = 0) ∧ ∃ K : Fidelity E, IsSkew K ∧ K ω = v) ∨
    ((ω v < 0) ∧ ∃ K : Fidelity E, IsSymm K ∧ IsPos K ∧ K ω = -v) := by
  rcases lt_trichotomy (ω v) 0 with h | h | h
  · exact Or.inr (Or.inr ⟨h, (metric_event_iff hGs hGp hω (-v)).2 (by simpa using h)⟩)
  · exact Or.inr (Or.inl ⟨h, (skew_event_iff hω v).2 h⟩)
  · exact Or.inl ⟨h, (metric_event_iff hGs hGp hω v).2 h⟩

/-! ## Global convergence of the two paths -/

section Global

variable [FiniteDimensional ℝ E]

/-- In finite dimensions a positive Fidelity is invertible. -/
theorem IsPos.exists_equiv {K : Fidelity E} (hK : IsPos K) :
    ∃ e : Covector E ≃L[ℝ] E, (e : Fidelity E) = K := by
  have hinj : Function.Injective (K : Covector E →ₗ[ℝ] E) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro α hα
    by_contra hne
    have h := hK α hne
    have h0 : K α = 0 := hα
    simp [power, h0] at h
  have hdim : Module.finrank ℝ (Covector E) = Module.finrank ℝ E := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq
  refine ⟨(LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv, ?_⟩
  ext α
  rfl

/-- **Representation theorem.** Given any reference geometry, a field of change `v` under the Will
`ω` is generated by some Path B metric field iff at each state the event does positive Work, or
both Will and change vanish. -/
theorem metric_representable_iff (g₀ : Metric E) (ω : E → Covector E) (v : E → E) :
    (∃ g : E → Metric E, ∀ x, (g x).raise (ω x) = v x) ↔
      ∀ x, 0 < ω x (v x) ∨ (ω x = 0 ∧ v x = 0) := by
  constructor
  · rintro ⟨g, hg⟩ x
    by_cases h : ω x = 0
    · right
      exact ⟨h, by rw [← hg x, h, map_zero]⟩
    · left
      rw [← hg x]
      exact (g x).raise_isPos _ h
  · intro h
    have : ∀ x, ∃ g : Metric E, g.raise (ω x) = v x := by
      intro x
      rcases h x with hpos | ⟨h1, h2⟩
      · have hs := absorb_isSymm g₀.raise_isSymm (ω x) (v x)
        have hp := absorb_isPos g₀.raise_isPos hpos
        obtain ⟨e, he⟩ := hp.exists_equiv
        refine ⟨Metric.ofFidelity e (he ▸ hs) (he ▸ hp), ?_⟩
        have h1 : absorb g₀.raise (ω x) (v x) (ω x) = v x := absorb_apply _ hpos.ne'
        rw [← he] at h1
        exact h1
      · exact ⟨g₀, by rw [h1, h2, map_zero]⟩
    exact ⟨fun x => (this x).choose, fun x => (this x).choose_spec⟩

/-- **Convergence theorem.** Every Path A system with positive Fidelity, *including any
antisymmetric deflection*, is a Path B system: a metric field exists with the same Will and
exactly the same histories. -/
theorem pathA_is_pathB (g₀ : Metric E) (K : E → Fidelity E) (ω : E → Covector E)
    (hK : ∀ x, IsPos (K x)) :
    ∃ g : E → Metric E, (∀ x, (g x).raise (ω x) = K x (ω x)) ∧
      ∀ x : ℝ → E, FollowsLaw K ω x ↔ FollowsLaw (fun y => (g y).raise) ω x := by
  obtain ⟨g, hg⟩ := (metric_representable_iff g₀ ω (fun x => K x (ω x))).2 (fun x => by
    by_cases h : ω x = 0
    · right; exact ⟨h, by simp [h]⟩
    · left; exact hK x _ h)
  exact ⟨g, hg, fun x => by simp only [FollowsLaw, hg]⟩

/-- **Separation theorem.** One metric serves *every* Will iff the Fidelity is symmetric and
positive. For a single fixed Will the paths converge; for freely chosen Wills they separate,
and the antisymmetric part is exactly what separates them. -/
theorem universal_metric_iff (K : Fidelity E) :
    (∃ g : Metric E, ∀ α, g.raise α = K α) ↔ IsSymm K ∧ IsPos K := by
  constructor
  · rintro ⟨g, hg⟩
    have : g.raise = K := ContinuousLinearMap.ext hg
    exact this ▸ ⟨g.raise_isSymm, g.raise_isPos⟩
  · rintro ⟨hs, hp⟩
    obtain ⟨e, he⟩ := hp.exists_equiv
    refine ⟨Metric.ofFidelity e (he ▸ hs) (he ▸ hp), fun α => ?_⟩
    exact DFunLike.congr_fun he α

omit [FiniteDimensional ℝ E] in
/-- **Obstruction.** If somewhere a nonzero Will does no Work, no metric field reproduces the
dynamics: pure deflection is exactly what Path B cannot express. -/
theorem not_metric_of_zero_power (K : E → Fidelity E) (ω : E → Covector E) {x : E}
    (hω : ω x ≠ 0) (h0 : power (K x) (ω x) = 0) :
    ¬ ∃ g : E → Metric E, ∀ y, (g y).raise (ω y) = K y (ω y) := by
  rintro ⟨g, hg⟩
  have h := (g x).raise_isPos _ hω
  unfold power at h h0
  rw [hg x, h0] at h
  exact lt_irrefl _ h

end Global

/-- The absorbing Fidelity depends smoothly on the state wherever positive Work is done. -/
theorem absorb_contDiffOn {n : WithTop ℕ∞} (G : Fidelity E) {ω : E → Covector E} {v : E → E}
    (hω : ContDiff ℝ n ω) (hv : ContDiff ℝ n v) :
    ContDiffOn ℝ n (fun x => absorb G (ω x) (v x)) {x | 0 < ω x (v x)} := by
  have hp : ContDiffOn ℝ n (fun x => (ω x (v x))⁻¹) {x | 0 < ω x (v x)} :=
    (hω.clm_apply hv).contDiffOn.inv (fun x hx => (ne_of_gt hx))
  have hev : ContDiff ℝ n (fun x => ev (v x)) :=
    ev_isBoundedLinearMap.contDiff.comp hv
  have h1 := hp.smul hv.contDiffOn
  have h2 := hp.smul hω.contDiffOn
  exact ((contDiffOn_const.sub (hω.contDiffOn.smulRight h1)).clm_comp
    (contDiffOn_const.clm_comp (contDiffOn_const.sub (hev.contDiffOn.smulRight h2)))).add
    (hev.contDiffOn.smulRight h1)

end ScienceOfReality
