import ScienceOfReality.PathA

/-!
# Two rotations: identical histories, different Work

Two systems on the plane share the law of motion `z' = i z`. In one, Will points outward and
Fidelity deflects it. In the other, Will itself circulates and Fidelity is perfect.
-/

namespace ScienceOfReality

open Complex MeasureTheory

/-- Perfect, symmetric Fidelity on the plane. -/
noncomputable def direct : Fidelity ℂ :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).smulRight (1 : ℂ) +
    (ContinuousLinearMap.apply ℝ ℝ I).smulRight I

/-- Fidelity that turns every Will by a quarter turn. -/
noncomputable def turning : Fidelity ℂ :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).smulRight I -
    (ContinuousLinearMap.apply ℝ ℝ I).smulRight (1 : ℂ)

/-- Outward Will, the differential of the Value `|z|²/2`. -/
noncomputable def outward (z : ℂ) : Covector ℂ := z.re • reCLM + z.im • imCLM

/-- Circulating Will. -/
noncomputable def circulating (z : ℂ) : Covector ℂ := -z.im • reCLM + z.re • imCLM

theorem direct_apply (α : Covector ℂ) : direct α = α 1 • (1 : ℂ) + α I • I := by simp [direct]

theorem turning_apply (α : Covector ℂ) : turning α = α 1 • I - α I • (1 : ℂ) := by simp [turning]

theorem covector_apply (α : Covector ℂ) (z : ℂ) : α z = z.re * α 1 + z.im * α I := by
  have h : z = z.re • (1 : ℂ) + z.im • I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [h]
  simp only [map_add, map_smul, smul_eq_mul]

theorem direct_isSymm : IsSymm direct := by
  intro α β
  simp only [direct_apply, map_add, map_smul, smul_eq_mul]
  ring

theorem direct_isPos : IsPos direct := by
  intro α hα
  have h : power direct α = α 1 ^ 2 + α I ^ 2 := by
    simp only [power, direct_apply, map_add, map_smul, smul_eq_mul]
    ring
  rw [h]
  by_contra hc
  have h1 : α 1 = 0 := by nlinarith [sq_nonneg (α 1), sq_nonneg (α I)]
  have h2 : α I = 0 := by nlinarith [sq_nonneg (α 1), sq_nonneg (α I)]
  exact hα (ContinuousLinearMap.ext fun z => by rw [covector_apply, h1, h2]; simp)

theorem turning_isSkew : IsSkew turning := by
  intro α β
  simp only [turning_apply, map_sub, map_smul, smul_eq_mul]
  ring

/-- Both systems have the same law of motion, `z' = i z`. -/
theorem same_motion (z : ℂ) :
    turning (outward z) = I * z ∧ direct (circulating z) = I * z := by
  constructor <;> apply Complex.ext <;> simp [turning_apply, direct_apply, outward, circulating]

theorem outward_hasValue : HasValue outward (fun z => (z.re ^ 2 + z.im ^ 2) / 2) := by
  intro z
  have h1 : HasFDerivAt (fun z : ℂ => z.re) reCLM z := reCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun z : ℂ => z.im) imCLM z := imCLM.hasFDerivAt
  have h := ((h1.pow 2).add (h2.pow 2)).const_mul (1 / 2 : ℝ)
  convert h using 1
  · ext w; simp; ring
  · ext w; simp [outward]; ring

/-- The shared history: uniform rotation. -/
noncomputable def orbit (t : ℝ) : ℂ := exp (t * I)

theorem orbit_hasDerivAt (t : ℝ) : HasDerivAt orbit (I * orbit t) t := by
  have h := ((ofRealCLM.hasDerivAt (x := t)).mul_const I).cexp
  have e : I * orbit t = cexp (ofRealCLM t * I) * (ofRealCLM 1 * I) := by
    simp [orbit, mul_comm]
  rw [e]
  exact h

theorem orbit_follows_both :
    FollowsLaw (fun _ => turning) outward orbit ∧
      FollowsLaw (fun _ => direct) circulating orbit :=
  ⟨fun t => by simpa only [(same_motion (orbit t)).1] using orbit_hasDerivAt t,
   fun t => by simpa only [(same_motion (orbit t)).2] using orbit_hasDerivAt t⟩

theorem orbit_closed : orbit 0 = orbit (2 * Real.pi) := by
  simp [orbit, Complex.exp_two_pi_mul_I]

theorem work_outward : work outward orbit 0 (2 * Real.pi) = 0 := by
  have h : ∀ t, outward (orbit t) (deriv orbit t) = 0 := by
    intro t
    rw [(orbit_hasDerivAt t).deriv]
    simp [outward]
    ring
  simp [work, h]

theorem work_circulating : work circulating orbit 0 (2 * Real.pi) = 2 * Real.pi := by
  have h : ∀ t, circulating (orbit t) (deriv orbit t) = 1 := by
    intro t
    rw [(orbit_hasDerivAt t).deriv]
    have h1 : (orbit t).re = Real.cos t := by simp [orbit, Complex.exp_ofReal_mul_I_re]
    have h2 : (orbit t).im = Real.sin t := by simp [orbit, Complex.exp_ofReal_mul_I_im]
    simp [circulating, h1, h2]
    nlinarith [Real.sin_sq_add_cos_sq t]
  simp [work, h]

/-- **Work is not visible in motion.** Two systems share the same closed history, yet one does no
Work and the other does `2π` per cycle. Observing change alone cannot reveal Work. -/
theorem same_history_different_work :
    ∃ (K₁ K₂ : Fidelity ℂ) (ω₁ ω₂ : ℂ → Covector ℂ) (x : ℝ → ℂ),
      (∀ z, K₁ (ω₁ z) = K₂ (ω₂ z)) ∧
      FollowsLaw (fun _ => K₁) ω₁ x ∧ FollowsLaw (fun _ => K₂) ω₂ x ∧
      work ω₁ x 0 (2 * Real.pi) = 0 ∧ work ω₂ x 0 (2 * Real.pi) = 2 * Real.pi :=
  ⟨turning, direct, outward, circulating, orbit,
    fun z => (same_motion z).1.trans (same_motion z).2.symm,
    orbit_follows_both.1, orbit_follows_both.2, work_outward, work_circulating⟩

/-- The circulating Will has no Value, a consequence of the cycle theorem `no_value_of_cycle`. -/
theorem circulating_has_no_value : ¬ ∃ V, HasValue circulating V := by
  refine no_value_of_cycle (fun _ => direct_isPos) orbit_follows_both.2 orbit_closed
    ⟨Real.pi, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, ?_⟩
  intro h
  have h1 := congrArg Complex.re h
  simp [orbit] at h1
  norm_num at h1

end ScienceOfReality
