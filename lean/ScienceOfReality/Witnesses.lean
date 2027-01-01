import ScienceOfReality.Duality
import ScienceOfReality.TwoRotations

/-!
# Witnesses: the hypotheses of the main theorems can be met

Explicit systems satisfying the assumptions, so that the theorems are not vacuous.
(`TwoRotations` supplies witnesses for the law of motion, both with and without a Value.)
-/

namespace ScienceOfReality

/-- A reference geometry exists on the plane. -/
theorem nonempty_metric_plane : Nonempty (Metric ℂ) := by
  obtain ⟨g, -⟩ := (universal_metric_iff direct).2 ⟨direct_isSymm, direct_isPos⟩
  exact ⟨g⟩

/-- A positive Fidelity with genuine deflection: not symmetric, yet every Will does Work. -/
theorem exists_pos_not_symm : ∃ K : Fidelity ℂ, IsPos K ∧ ¬ IsSymm K := by
  refine ⟨direct + turning, fun α hα => ?_, fun h => ?_⟩
  · rw [power_add_skew _ _ turning_isSkew]
    exact direct_isPos α hα
  · have h1 := h Complex.reCLM Complex.imCLM
    simp [direct_apply, turning_apply] at h1
    norm_num at h1

/-- Differentiating a time-varying strength times a fixed vector. -/
theorem hasDerivAt_strength_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (y : F) {c : ℝ → ℝ} {c' t : ℝ} (h : HasDerivAt c c' t) :
    HasDerivAt (fun s => c s • y) (c' • y) t := h.smul_const y

/-- The unit Fidelity on the line. -/
noncomputable def unitLine : Fidelity ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)

/-- Dynamic Fidelity has a nonconstant history defined for all time. -/
theorem exists_dynamicLaw :
    ∃ x k : ℝ → ℝ, DynamicLaw (fun _ => unitLine) (fun _ => ContinuousLinearMap.id ℝ ℝ) 1 x k ∧
      HasValue (fun _ : ℝ => ContinuousLinearMap.id ℝ ℝ) (fun y => y) ∧ k 0 < k 1 := by
  refine ⟨Real.exp, Real.exp, ⟨fun t => ?_, fun t => ?_⟩, fun x => hasFDerivAt_id x, ?_⟩
  · simpa [unitLine] using Real.hasDerivAt_exp t
  · simpa [unitLine] using Real.hasDerivAt_exp t
  · exact Real.exp_lt_exp.2 one_pos

/-- Tensor learning has a symmetric positive history for all `t < 1`, with strength `1/(1-t)`:
it reaches the singularity predicted by the learning budget exactly at `t = 1`. -/
theorem exists_learning_history :
    ∃ K : ℝ → Fidelity ℝ, ∀ t < 1, LearnsAt 1 K (fun _ => ContinuousLinearMap.id ℝ ℝ) t ∧
      IsSymm (K t) ∧ IsPos (K t) ∧ power (K t) (ContinuousLinearMap.id ℝ ℝ) = (1 - t)⁻¹ := by
  refine ⟨fun t => (1 - t)⁻¹ • unitLine, fun t ht => ?_⟩
  have h1 : 0 < 1 - t := by linarith
  have hlin : ∀ (α : Covector ℝ) (r : ℝ), α r = r * α 1 := fun α r => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have happ : ∀ (r : ℝ) (β : Covector ℝ), (r • unitLine) β = r * β 1 := fun r β => rfl
  refine ⟨?_, fun α β => ?_, fun α hα => ?_, ?_⟩
  · have h0 : HasDerivAt (fun s : ℝ => (1 - s)⁻¹) ((1 - t)⁻¹ ^ 2) t := by
      refine (((hasDerivAt_id t).const_sub 1).inv h1.ne').congr_deriv ?_
      simp
    have key : (1 : ℝ) • (ev (((1 - t)⁻¹ • unitLine) (ContinuousLinearMap.id ℝ ℝ))).smulRight
        (((1 - t)⁻¹ • unitLine) (ContinuousLinearMap.id ℝ ℝ)) = (1 - t)⁻¹ ^ 2 • unitLine := by
      refine ContinuousLinearMap.ext fun α => ?_
      change 1 * (α ((1 - t)⁻¹ * 1) * ((1 - t)⁻¹ * 1)) = (1 - t)⁻¹ ^ 2 * α 1
      rw [hlin α ((1 - t)⁻¹ * 1)]
      ring
    change HasDerivAt (fun s : ℝ => (1 - s)⁻¹ • unitLine) ((1 : ℝ) • (ev (((1 - t)⁻¹ • unitLine)
      (ContinuousLinearMap.id ℝ ℝ))).smulRight (((1 - t)⁻¹ • unitLine)
      (ContinuousLinearMap.id ℝ ℝ))) t
    rw [key]
    exact hasDerivAt_strength_smul (F := Covector ℝ →L[ℝ] ℝ) unitLine h0
  · rw [happ, happ, hlin α ((1 - t)⁻¹ * β 1), hlin β ((1 - t)⁻¹ * α 1)]
    ring
  · have h2 : α 1 ≠ 0 := by
      intro h0
      exact hα (ContinuousLinearMap.ext fun r => by rw [hlin, h0]; simp)
    have h3 : power ((1 - t)⁻¹ • unitLine) α = (1 - t)⁻¹ * (α 1 * α 1) := by
      unfold power
      rw [happ, hlin α ((1 - t)⁻¹ * α 1)]
      ring
    rw [h3]
    exact mul_pos (inv_pos.2 h1) (mul_self_pos.2 h2)
  · simp [power, unitLine]

end ScienceOfReality
