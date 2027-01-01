import ScienceOfReality.PathC
import ScienceOfReality.Dynamic

/-!
# Duality: learning is nonlinear in Path A and linear in Path B

In Path A, tensor learning reads `K' = η (Kω) ⊗ (Kω)`, a nonlinear (Riccati) law.
For the Path B metric `g = K⁻¹` the same law is `g' = -η ω ⊗ ω`: linear, and solved by integration.
All statements are local in time, because learning may end in a singularity.
-/

namespace ScienceOfReality

open MeasureTheory

section Inverse

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [CompleteSpace F]

/-- Derivative of the inverse of a moving operator: `(A⁻¹)' = -A⁻¹ A' A⁻¹`. -/
theorem hasDerivAt_clm_inverse {A : ℝ → F →L[ℝ] G} {A' : F →L[ℝ] G} {t : ℝ}
    (hA : HasDerivAt A A' t) (e : F ≃L[ℝ] G) (he : (e : F →L[ℝ] G) = A t) :
    HasDerivAt (fun s => (A s).inverse) (-((A t).inverse.comp (A'.comp (A t).inverse))) t := by
  have hdiff : DifferentiableAt ℝ (fun s => (A s).inverse) t := by
    have h1 : DifferentiableAt ℝ ContinuousLinearMap.inverse (A t) := by
      rw [← he]
      exact (contDiffAt_map_inverse (n := 1) e).differentiableAt one_ne_zero
    exact h1.comp t hA.differentiableAt
  have hg := hdiff.hasDerivAt
  refine hg.congr_deriv ?_
  have hev : ∀ᶠ s in nhds t, ∃ e' : F ≃L[ℝ] G, (e' : F →L[ℝ] G) = A s :=
    hA.continuousAt.eventually (he ▸ e.nhds)
  ext u
  have hAt : ∀ y, A t ((A t).inverse y) = y := fun y => by
    rw [← he, ContinuousLinearMap.inverse_equiv]; simp
  have hprod := hg.clm_apply (hA.clm_apply (hasDerivAt_const t ((A t).inverse u)))
  have hconst : HasDerivAt (fun s => (A s).inverse (A s ((A t).inverse u))) 0 t := by
    refine (hasDerivAt_const t ((A t).inverse u)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with s ⟨e', he'⟩
    rw [← he', ContinuousLinearMap.inverse_equiv]
    simp
  have h0 := hprod.unique hconst
  rw [map_zero, add_zero, hAt] at h0
  simpa using eq_neg_of_add_eq_zero_left h0

end Inverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {η : ℝ} {K : ℝ → Fidelity E} {ω : ℝ → Covector E} {t : ℝ}

/-- The learning law at time `t`, for a Will `ω` that may vary in time. -/
def LearnsAt (η : ℝ) (K : ℝ → Fidelity E) (ω : ℝ → Covector E) (t : ℝ) : Prop :=
  HasDerivAt K (η • (ev (K t (ω t))).smulRight (K t (ω t))) t

/-- **Duality theorem.** While Fidelity learns by the nonlinear law `K' = η Kω ⊗ Kω`, its metric
`g = K⁻¹` obeys the linear law `g' = -η ω ⊗ ω`. -/
theorem metric_learning_linear (h : LearnsAt η K ω t) (hs : IsSymm (K t)) (hp : IsPos (K t)) :
    HasDerivAt (fun s => (K s).inverse) (-(η • (ω t).smulRight (ω t))) t := by
  obtain ⟨e, he⟩ := hp.exists_equiv
  refine (hasDerivAt_clm_inverse h e he).congr_deriv ?_
  have h1 : ∀ y, K t ((K t).inverse y) = y := fun y => by
    rw [← he, ContinuousLinearMap.inverse_equiv]; simp
  have h2 : ∀ β, (K t).inverse (K t β) = β := fun β => by
    rw [← he, ContinuousLinearMap.inverse_equiv]; simp
  ext u w
  have h3 : ((K t).inverse u) (K t (ω t)) = ω t u := by rw [hs, h1]
  simp [h2, h3]

/-- **Exact solution.** Along any learning history, the metric in each direction `u` decreases by
exactly `η` times the accumulated squared Will in that direction. -/
theorem metric_learning_integral {T : ℝ} (hT : 0 ≤ T) (hω : ContinuousOn ω (Set.Icc 0 T))
    (h : ∀ t ∈ Set.Icc 0 T, LearnsAt η K ω t) (hs : ∀ t ∈ Set.Icc 0 T, IsSymm (K t))
    (hp : ∀ t ∈ Set.Icc 0 T, IsPos (K t)) (u : E) :
    (K T).inverse u u = (K 0).inverse u u - η * ∫ t in (0 : ℝ)..T, (ω t u) ^ 2 := by
  have hd : ∀ t ∈ Set.uIcc 0 T, HasDerivAt (fun s => (K s).inverse u u) (-η * (ω t u) ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    have h1 := ((metric_learning_linear (h t ht) (hs t ht) (hp t ht)).clm_apply
      (hasDerivAt_const t u)).clm_apply (hasDerivAt_const t u)
    refine h1.congr_deriv ?_
    simp [pow_two]
  have hc : ContinuousOn (fun t => -η * (ω t u) ^ 2) (Set.uIcc 0 T) := by
    rw [Set.uIcc_of_le hT]
    exact continuousOn_const.mul ((hω.clm_apply continuousOn_const).pow 2)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hi
  linarith

/-- **Learning budget.** However Will varies, as long as learning stays nonsingular its accumulated
squared intensity in each direction is less than the initial metric divided by `η`. -/
theorem learning_budget {T : ℝ} (hT : 0 ≤ T) (hη : 0 < η) (hω : ContinuousOn ω (Set.Icc 0 T))
    (h : ∀ t ∈ Set.Icc 0 T, LearnsAt η K ω t) (hs : ∀ t ∈ Set.Icc 0 T, IsSymm (K t))
    (hp : ∀ t ∈ Set.Icc 0 T, IsPos (K t)) {u : E} (hu : u ≠ 0) :
    ∫ t in (0 : ℝ)..T, (ω t u) ^ 2 < (K 0).inverse u u / η := by
  have hsol := metric_learning_integral hT hω h hs hp u
  have hpT := hp T ⟨hT, le_rfl⟩
  obtain ⟨e, he⟩ := hpT.exists_equiv
  have h1 : K T ((K T).inverse u) = u := by
    rw [← he, ContinuousLinearMap.inverse_equiv]; simp
  have hne : (K T).inverse u ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h1
    exact hu h1.symm
  have hpos := hpT _ hne
  unfold power at hpos
  rw [h1] at hpos
  rw [lt_div_iff₀ hη]
  linarith

/-- **Construction of learning histories.** Conversely, integrating the linear metric law and
inverting produces a solution of the nonlinear Fidelity law, wherever the metric is invertible. -/
theorem learnsAt_of_metric {g : ℝ → E →L[ℝ] Covector E}
    (hg : HasDerivAt g (-(η • (ω t).smulRight (ω t))) t) (hsymm : ∀ u v, g t u v = g t v u)
    (e : E ≃L[ℝ] Covector E) (he : (e : E →L[ℝ] Covector E) = g t) :
    LearnsAt η (fun s => (g s).inverse) ω t := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine (hasDerivAt_clm_inverse hg e he).congr_deriv ?_
  have h1 : ∀ α, g t ((g t).inverse α) = α := fun α => by
    rw [← he, ContinuousLinearMap.inverse_equiv]; simp
  ext α
  have h2 : ω t ((g t).inverse α) = α ((g t).inverse (ω t)) := by
    have h3 := hsymm ((g t).inverse α) ((g t).inverse (ω t))
    rw [h1, h1] at h3
    exact h3.symm
  simp [h2]

/-- **Even-handed learning amplifies inequality.** If learning lowers two metric strengths `a < b`
by the same amount `c`, their ratio strictly grows: balanced Wills do not reduce anisotropy. -/
theorem even_learning_amplifies {a b c : ℝ} (hab : a < b) (hc : 0 < c) (hca : c < a) :
    b / a < (b - c) / (a - c) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

end ScienceOfReality
