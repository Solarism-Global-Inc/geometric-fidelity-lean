import ScienceOfReality.PathA

/-!
# Dynamic Fidelity: Work reshapes the geometry
-/

namespace ScienceOfReality

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scalar dynamic Fidelity. The Fidelity is `k(t) • G(I)`, and its strength `k` changes at `η`
times the rate of Work. `η > 0` is learning, `η < 0` is fatigue. -/
structure DynamicLaw (G : E → Fidelity E) (ω : E → Covector E) (η : ℝ) (x : ℝ → E) (k : ℝ → ℝ) :
    Prop where
  motion : ∀ t, HasDerivAt x (k t • G (x t) (ω (x t))) t
  adapt : ∀ t, HasDerivAt k (η * ω (x t) (k t • G (x t) (ω (x t)))) t

variable {G : E → Fidelity E} {ω : E → Covector E} {V : E → ℝ} {η : ℝ} {x : ℝ → E} {k : ℝ → ℝ}

/-- **Value-Fidelity conservation law.** When Work reshapes Fidelity, `k - η V` never changes. -/
theorem fidelity_value_conserved (hV : HasValue ω V) (h : DynamicLaw G ω η x k) (s t : ℝ) :
    k s - η * V (x s) = k t - η * V (x t) := by
  have hd : ∀ t, HasDerivAt (fun t => k t - η * V (x t)) 0 t := by
    intro t
    have h1 := (h.adapt t).sub (((hV (x t)).comp_hasDerivAt t (h.motion t)).const_mul η)
    rw [sub_self] at h1
    exact h1
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s t

/-- **Fatigue bound.** If Work wears Fidelity down and Fidelity cannot be negative, the total gain
in Value is at most the initial Fidelity divided by the fatigue rate. -/
theorem fatigue_bound (hV : HasValue ω V) (h : DynamicLaw G ω η x k) (hη : η < 0) {a b : ℝ}
    (hk : 0 ≤ k b) : V (x b) - V (x a) ≤ k a / (-η) := by
  have hc := fidelity_value_conserved hV h a b
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- **Learning bound.** If Value is bounded above, so is the Fidelity that learning can reach. -/
theorem learning_bound (hV : HasValue ω V) (h : DynamicLaw G ω η x k) (hη : 0 ≤ η) {Vmax : ℝ}
    (hmax : ∀ y, V y ≤ Vmax) (a b : ℝ) : k b ≤ k a + η * (Vmax - V (x a)) := by
  have hc := fidelity_value_conserved hV h a b
  nlinarith [mul_le_mul_of_nonneg_left (hmax (x b)) hη]

/-- Without assuming any Value: the change in Fidelity is exactly `η` times the Work done. -/
theorem fidelity_change_eq_work (h : DynamicLaw G ω η x k) (hω : Continuous ω) (hG : Continuous G)
    (a b : ℝ) : k b - k a = η * work ω x a b := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (h.motion t).continuousAt
  have hkc : Continuous k := continuous_iff_continuousAt.2 fun t => (h.adapt t).continuousAt
  have hc : Continuous (fun t => η * ω (x t) (k t • G (x t) (ω (x t)))) :=
    continuous_const.mul ((hω.comp hxc).clm_apply
      (hkc.smul ((hG.comp hxc).clm_apply (hω.comp hxc))))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h.adapt t)
    (hc.intervalIntegrable a b)
  rw [← hi, intervalIntegral.integral_const_mul]
  unfold work
  congr 1
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  rw [(h.motion t).deriv]

/-- **Arrow theorem.** With learning, a history may return to the same Information, but if Work was
done in between, Fidelity is strictly greater: the full state never recurs. -/
theorem fidelity_arrow (h : DynamicLaw G ω η x k) (hω : Continuous ω) (hG : Continuous G)
    (hη : 0 < η) {a b : ℝ} (hW : 0 < work ω x a b) : k a < k b := by
  have := fidelity_change_eq_work h hω hG a b
  have := mul_pos hη hW
  linarith

/-- Tensor dynamic Fidelity: each realized change `v` strengthens Fidelity along `v`. -/
def TensorLearning (η : ℝ) (K : ℝ → Fidelity E) (v : ℝ → E) : Prop :=
  ∀ t, HasDerivAt K
    (η • (ContinuousLinearMap.apply ℝ ℝ (v t) : Covector E →L[ℝ] ℝ).smulRight (v t)) t

theorem tensor_pairing_hasDerivAt {K : ℝ → Fidelity E} {v : ℝ → E} (h : TensorLearning η K v)
    (α β : Covector E) (t : ℝ) :
    HasDerivAt (fun s => α (K s β)) (η * (β (v t) * α (v t))) t := by
  have h1 := (h t).clm_apply (hasDerivAt_const t β)
  have h2 := α.hasFDerivAt.comp_hasDerivAt t h1
  refine h2.congr_deriv ?_
  change α (η • (β (v t) • v t) + K t 0) = _
  rw [map_zero, add_zero, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Under tensor learning, Fidelity never decreases for any Will. -/
theorem tensor_power_monotone {K : ℝ → Fidelity E} {v : ℝ → E} (h : TensorLearning η K v)
    (hη : 0 ≤ η) (α : Covector E) : Monotone (fun t => power (K t) α) :=
  monotone_of_deriv_nonneg (fun t => (tensor_pairing_hasDerivAt h α α t).differentiableAt)
    (fun t => by
      have h1 := (tensor_pairing_hasDerivAt h α α t).deriv
      have h2 : 0 ≤ η * (α (v t) * α (v t)) := mul_nonneg hη (mul_self_nonneg _)
      unfold power
      rw [h1]
      exact h2)

/-- Learning keeps a positive Fidelity positive at all later times. -/
theorem tensor_isPos {K : ℝ → Fidelity E} {v : ℝ → E} (h : TensorLearning η K v) (hη : 0 ≤ η)
    {a b : ℝ} (hab : a ≤ b) (hK : IsPos (K a)) : IsPos (K b) :=
  fun α hα => (hK α hα).trans_le (tensor_power_monotone h hη α hab)

/-- Learning never creates an antisymmetric part: a symmetric Fidelity stays symmetric. -/
theorem tensor_isSymm {K : ℝ → Fidelity E} {v : ℝ → E} (h : TensorLearning η K v)
    {a : ℝ} (hK : IsSymm (K a)) (b : ℝ) : IsSymm (K b) := by
  intro α β
  have hd : ∀ t, HasDerivAt (fun s => α (K s β) - β (K s α)) 0 t := by
    intro t
    have h1 := (tensor_pairing_hasDerivAt h α β t).sub (tensor_pairing_hasDerivAt h β α t)
    convert h1 using 1
    ring
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) b a
  have h0 := hK α β
  linarith

/-- Under a constant Will, realized change obeys `v' = η (α v) v`. -/
theorem learning_velocity_hasDerivAt {K : ℝ → Fidelity E} {v : ℝ → E} (h : TensorLearning η K v)
    {α : Covector E} (hv : ∀ t, v t = K t α) (t : ℝ) :
    HasDerivAt v ((η * α (v t)) • v t) t := by
  have h1 := (h t).clm_apply (hasDerivAt_const t α)
  have h2 : HasDerivAt v _ t := h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hv)
  refine h2.congr_deriv ?_
  change η • (α (v t) • v t) + K t 0 = _
  rw [map_zero, add_zero, smul_smul]

/-- **Lock-in theorem.** Under a constant Will, tensor learning never turns realized change: it
amplifies the initial direction by a positive factor. Any initial misalignment is permanent. -/
theorem learning_locks_direction {K : ℝ → Fidelity E} {v : ℝ → E} (h : TensorLearning η K v)
    {α : Covector E} (hv : ∀ t, v t = K t α) (t : ℝ) : ∃ c : ℝ, 0 < c ∧ v t = c • v 0 := by
  have hd := learning_velocity_hasDerivAt h hv
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hac : Continuous (fun s => η * α (v s)) := continuous_const.mul (α.continuous.comp hvc)
  let A : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, η * α (v s)
  have hA : ∀ t, HasDerivAt A (η * α (v t)) t := fun t =>
    (hac.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hw : ∀ t, HasDerivAt (fun t => Real.exp (-A t) • v t) 0 t := by
    intro t
    refine ((hA t).neg.exp.smul (hd t)).congr_deriv ?_
    module
  have hc := is_const_of_deriv_eq_zero (fun t => (hw t).differentiableAt)
    (fun t => (hw t).deriv) t 0
  have hA0 : A 0 = 0 := by simp [A]
  simp only [hA0, neg_zero, Real.exp_zero, one_smul] at hc
  refine ⟨Real.exp (A t), Real.exp_pos _, ?_⟩
  rw [← hc, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

/-- **Learning singularity.** Unlimited tensor learning under a constant working Will cannot last
forever: no such history exists for all time. -/
theorem learning_singularity (hη : 0 < η) {α : Covector E} :
    ¬ ∃ (K : ℝ → Fidelity E) (v : ℝ → E), TensorLearning η K v ∧ (∀ t, v t = K t α) ∧
      0 < α (v 0) := by
  rintro ⟨K, v, h, hv, h0⟩
  have hpd : ∀ t, HasDerivAt (fun t => α (v t)) (η * α (v t) ^ 2) t := by
    intro t
    refine (α.hasFDerivAt.comp_hasDerivAt t (learning_velocity_hasDerivAt h hv t)).congr_deriv ?_
    rw [map_smul, smul_eq_mul]
    ring
  have hmono : Monotone (fun t => α (v t)) :=
    monotone_of_deriv_nonneg (fun t => (hpd t).differentiableAt) (fun t => by
      rw [(hpd t).deriv]; positivity)
  have hpos : ∀ t, 0 ≤ t → 0 < α (v t) := fun t ht => h0.trans_le (hmono ht)
  have hf : ∀ t, 0 ≤ t → HasDerivAt (fun t => (α (v t))⁻¹ + η * t) 0 t := by
    intro t ht
    have hne := (hpos t ht).ne'
    refine (((hpd t).inv hne).add ((hasDerivAt_id t).const_mul η)).congr_deriv ?_
    field_simp
    ring
  let T : ℝ := (α (v 0))⁻¹ / η
  have hT : 0 ≤ T := by positivity
  have hc := constant_of_has_deriv_right_zero (a := 0) (b := T)
    (fun t ht => (hf t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hf t ht.1).hasDerivWithinAt) T ⟨hT, le_rfl⟩
  have hηT : η * T = (α (v 0))⁻¹ := by simp only [T]; field_simp
  have hTp := inv_pos.2 (hpos T hT)
  simp only [mul_zero, add_zero, hηT] at hc
  linarith

end ScienceOfReality
