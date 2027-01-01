import ScienceOfReality.Core

/-!
# Path B: Will as vector field, Fidelity as metric tensor

Part 1 fixes one state and uses its inner product as the metric, to study Fidelity as a *measure*
(the alignment of Will and realized change) against Fidelity as a *property* (the operator).
Part 2 defines metrics intrinsically.
-/

namespace ScienceOfReality

section Alignment

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Fidelity as a measure: the cosine of the angle between Will and realized change. -/
noncomputable def alignment (w v : H) : ℝ := inner ℝ w v / (‖w‖ * ‖v‖)

/-- **Rigidity of perfect Fidelity.** Every Will is realized with perfect alignment if and only if
the Fidelity operator is a positive multiple of the identity. -/
theorem perfect_alignment_iff [Nontrivial H] (A : H →L[ℝ] H) :
    (∀ w, w ≠ 0 → alignment w (A w) = 1) ↔ ∃ c : ℝ, 0 < c ∧ ∀ w, A w = c • w := by
  constructor
  · intro h
    have hr : ∀ w, w ≠ 0 → ∃ r : ℝ, 0 < r ∧ A w = r • w := fun w hw =>
      ((real_inner_div_norm_mul_norm_eq_one_iff w (A w)).1 (h w hw)).2
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
    obtain ⟨r₀, hr₀, hA₀⟩ := hr x₀ hx₀
    refine ⟨r₀, hr₀, fun w => ?_⟩
    by_cases hw : w = 0
    · simp [hw]
    by_cases hy : w + x₀ = 0
    · have : w = -x₀ := eq_neg_of_add_eq_zero_left hy
      simp [this, hA₀]
    obtain ⟨r₁, -, hA₁⟩ := hr w hw
    obtain ⟨r, -, hA⟩ := hr _ hy
    have e : (r - r₁) • w = (r₀ - r) • x₀ := by
      rw [map_add, hA₁, hA₀, smul_add] at hA
      rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add, ← hA, add_comm]
    by_cases hrr : r - r₁ = 0
    · rw [hrr, zero_smul] at e
      have h0 : r₀ - r = 0 := (smul_eq_zero.1 e.symm).resolve_right hx₀
      rw [hA₁]
      congr 1
      linarith
    · have hws : w = ((r - r₁)⁻¹ * (r₀ - r)) • x₀ := by
        rw [mul_smul, ← e, smul_smul, inv_mul_cancel₀ hrr, one_smul]
      rw [hws, map_smul, hA₀, smul_comm]
  · rintro ⟨c, hc, hA⟩ w hw
    exact (real_inner_div_norm_mul_norm_eq_one_iff w (A w)).2 ⟨hw, c, hc, hA w⟩

/-- For a symmetric positive operator bounded by `c`, `‖B x‖² ≤ c ⟪B x, x⟫`. -/
theorem norm_sq_le_of_symm_pos {B : H →L[ℝ] H} {c : ℝ} (hc : 0 ≤ c)
    (hsymm : ∀ x y, inner ℝ (B x) y = inner ℝ x (B y)) (hpos : ∀ x, 0 ≤ inner ℝ (B x) x)
    (hbd : ∀ x, inner ℝ (B x) x ≤ c * ‖x‖ ^ 2) (x : H) :
    ‖B x‖ ^ 2 ≤ c * inner ℝ (B x) x := by
  have expand : ∀ t : ℝ, inner ℝ (B (x - t • B x)) (x - t • B x)
      = inner ℝ (B x) x - 2 * t * ‖B x‖ ^ 2 + t ^ 2 * inner ℝ (B (B x)) (B x) := by
    intro t
    have h1 : inner ℝ (B (B x)) x = ‖B x‖ ^ 2 := by
      rw [hsymm, real_inner_self_eq_norm_sq]
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, h1, real_inner_self_eq_norm_sq]
    ring
  have hb := hbd (B x)
  rcases hc.eq_or_lt with h0 | hc'
  · have h1 := hpos (x - (1 : ℝ) • B x)
    rw [expand] at h1
    have h2 := hbd x
    rw [← h0] at h2 hb ⊢
    nlinarith
  · have h1 := hpos (x - c⁻¹ • B x)
    rw [expand] at h1
    have h3 : (c⁻¹) ^ 2 * inner ℝ (B (B x)) (B x) ≤ (c⁻¹) ^ 2 * (c * ‖B x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    have h4 : (c⁻¹) ^ 2 * (c * ‖B x‖ ^ 2) = c⁻¹ * ‖B x‖ ^ 2 := by field_simp
    have h5 : c⁻¹ * ‖B x‖ ^ 2 ≤ inner ℝ (B x) x := by linarith
    calc ‖B x‖ ^ 2 = c * (c⁻¹ * ‖B x‖ ^ 2) := by field_simp
      _ ≤ c * inner ℝ (B x) x := mul_le_mul_of_nonneg_left h5 hc

variable {A : H →L[ℝ] H} {m M : ℝ}

/-- Operator inequality behind the Fidelity bound. -/
theorem norm_sq_add_le (hsymm : ∀ x y, inner ℝ (A x) y = inner ℝ x (A y))
    (hm : ∀ x, m * ‖x‖ ^ 2 ≤ inner ℝ (A x) x) (hM : ∀ x, inner ℝ (A x) x ≤ M * ‖x‖ ^ 2)
    (hmM : m ≤ M) (x : H) :
    ‖A x‖ ^ 2 + m * M * ‖x‖ ^ 2 ≤ (m + M) * inner ℝ (A x) x := by
  have h := norm_sq_le_of_symm_pos (B := A - m • ContinuousLinearMap.id ℝ H) (c := M - m)
    (by linarith)
    (fun x y => by simp [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hsymm])
    (fun x => by
      have := hm x
      simp [inner_sub_left, real_inner_smul_left]; linarith)
    (fun x => by
      have := hM x
      simp [inner_sub_left, real_inner_smul_left]; linarith) x
  have e1 : ‖(A - m • ContinuousLinearMap.id ℝ H) x‖ ^ 2
      = ‖A x‖ ^ 2 - 2 * m * inner ℝ (A x) x + m ^ 2 * ‖x‖ ^ 2 := by
    have : (A - m • ContinuousLinearMap.id ℝ H) x = A x - m • x := by simp
    rw [this, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs]
    ring
  have e2 : inner ℝ ((A - m • ContinuousLinearMap.id ℝ H) x) x
      = inner ℝ (A x) x - m * ‖x‖ ^ 2 := by
    simp [inner_sub_left, real_inner_smul_left]
  rw [e1, e2] at h
  nlinarith

/-- **Fidelity bound.** If the Fidelity operator is symmetric with strengths between `m` and `M`,
then realized change is aligned with Will at least to `2√(mM)/(m+M)`. The strengths of the
operator bound the measured alignment. -/
theorem alignment_ge (hsymm : ∀ x y, inner ℝ (A x) y = inner ℝ x (A y)) (hm0 : 0 < m)
    (hm : ∀ x, m * ‖x‖ ^ 2 ≤ inner ℝ (A x) x) (hM : ∀ x, inner ℝ (A x) x ≤ M * ‖x‖ ^ 2)
    {w : H} (hw : w ≠ 0) : 2 * √(m * M) / (m + M) ≤ alignment w (A w) := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hmM : m ≤ M := le_of_mul_le_mul_right ((hm w).trans (hM w)) (by positivity)
  have hM0 : 0 < M := hm0.trans_le hmM
  have hq : 0 < inner ℝ (A w) w := lt_of_lt_of_le (by positivity) (hm w)
  have hAw : 0 < ‖A w‖ := by
    rw [norm_pos_iff]; intro h; rw [h, inner_zero_left] at hq; exact lt_irrefl _ hq
  have key := norm_sq_add_le hsymm hm hM hmM w
  have hs : √(m * M) ^ 2 = m * M := Real.sq_sqrt (by positivity)
  have amgm : 2 * √(m * M) * (‖w‖ * ‖A w‖) ≤ (m + M) * inner ℝ (A w) w := by
    nlinarith [sq_nonneg (‖A w‖ - √(m * M) * ‖w‖)]
  unfold alignment
  rw [div_le_div_iff₀ (by linarith) (by positivity), real_inner_comm]
  linarith

/-- **Price of absorption.** A metric that explains an event of alignment `φ` must have strengths
satisfying `m ≤ φ² M`. As change turns sideways to Will, the required anisotropy is unbounded. -/
theorem absorption_price (hsymm : ∀ x y, inner ℝ (A x) y = inner ℝ x (A y)) (hm0 : 0 < m)
    (hm : ∀ x, m * ‖x‖ ^ 2 ≤ inner ℝ (A x) x) (hM : ∀ x, inner ℝ (A x) x ≤ M * ‖x‖ ^ 2)
    {w : H} (hw : w ≠ 0) : m ≤ alignment w (A w) ^ 2 * M := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hmM : m ≤ M := le_of_mul_le_mul_right ((hm w).trans (hM w)) (by positivity)
  have hM0 : 0 < M := hm0.trans_le hmM
  have hs : √(m * M) ^ 2 = m * M := Real.sq_sqrt (by positivity)
  have h1 : √(m * M) / M ≤ alignment w (A w) := by
    refine le_trans ?_ (alignment_ge hsymm hm0 hm hM hw)
    rw [div_le_div_iff₀ hM0 (by linarith)]
    nlinarith [Real.sqrt_nonneg (m * M)]
  have h2 : (√(m * M) / M) ^ 2 ≤ alignment w (A w) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (√(m * M) / M) ^ 2 * M = m := by rw [div_pow, hs]; field_simp
  calc m = (√(m * M) / M) ^ 2 * M := h3.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 hM0.le

/-- **Misalignment budget.** Adding a deflection `J` of size at most `j`, the inverse alignment
is at most an anisotropy term plus a deflection term. -/
theorem misalignment_budget {J : H →L[ℝ] H} {j : ℝ}
    (hsymm : ∀ x y, inner ℝ (A x) y = inner ℝ x (A y)) (hm0 : 0 < m)
    (hm : ∀ x, m * ‖x‖ ^ 2 ≤ inner ℝ (A x) x) (hM : ∀ x, inner ℝ (A x) x ≤ M * ‖x‖ ^ 2)
    (hJ : ∀ x, inner ℝ (J x) x = 0) (hj : ∀ x, ‖J x‖ ≤ j * ‖x‖) {w : H} (hw : w ≠ 0) :
    (alignment w ((A + J) w))⁻¹ ≤ (m + M) / (2 * √(m * M)) + j / m := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hmM : m ≤ M := le_of_mul_le_mul_right ((hm w).trans (hM w)) (by positivity)
  have hM0 : 0 < M := hm0.trans_le hmM
  have hq : 0 < inner ℝ (A w) w := lt_of_lt_of_le (by positivity) (hm w)
  have key := norm_sq_add_le hsymm hm hM hmM w
  have hspos : 0 < √(m * M) := Real.sqrt_pos.2 (by positivity)
  have hs : √(m * M) ^ 2 = m * M := Real.sq_sqrt (by positivity)
  have amgm : 2 * √(m * M) * (‖w‖ * ‖A w‖) ≤ (m + M) * inner ℝ (A w) w := by
    nlinarith [sq_nonneg (‖A w‖ - √(m * M) * ‖w‖)]
  have hin : inner ℝ w ((A + J) w) = inner ℝ (A w) w := by
    rw [real_inner_comm]
    have : (A + J) w = A w + J w := rfl
    rw [this, inner_add_left, hJ, add_zero]
  have htri : ‖(A + J) w‖ ≤ ‖A w‖ + j * ‖w‖ :=
    (norm_add_le (A w) (J w)).trans (by linarith [hj w])
  have hj0 : 0 ≤ j := by
    have := (norm_nonneg _).trans (hj w)
    exact nonneg_of_mul_nonneg_left this hwn
  have t1 : ‖w‖ * ‖A w‖ ≤ (m + M) / (2 * √(m * M)) * inner ℝ (A w) w := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have t2 : j * ‖w‖ ^ 2 ≤ j / m * inner ℝ (A w) w := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
    nlinarith [hm w]
  unfold alignment
  rw [inv_div, hin, div_le_iff₀ hq]
  nlinarith [mul_le_mul_of_nonneg_left htri hwn.le]

/-- **Sharpness.** The Fidelity bound is attained: for all `0 < m ≤ M` there is a Fidelity on the
plane with strengths exactly `m` and `M`, and a Will, whose alignment is `2√(mM)/(m+M)`. -/
theorem alignment_bound_sharp {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) :
    ∃ A : ℂ →L[ℝ] ℂ, (∀ x y, inner ℝ (A x) y = inner ℝ x (A y)) ∧
      (∀ x, m * ‖x‖ ^ 2 ≤ inner ℝ (A x) x) ∧ (∀ x, inner ℝ (A x) x ≤ M * ‖x‖ ^ 2) ∧
      ∃ w, w ≠ 0 ∧ alignment w (A w) = 2 * √(m * M) / (m + M) := by
  have hM : 0 < M := hm.trans_le hmM
  let A : ℂ →L[ℝ] ℂ := Complex.reCLM.smulRight (m : ℂ) + Complex.imCLM.smulRight (M * Complex.I)
  have hre : ∀ x, (A x).re = m * x.re := fun x => by simp [A, mul_comm]
  have him : ∀ x, (A x).im = M * x.im := fun x => by simp [A, mul_comm]
  have hin : ∀ x y : ℂ, inner ℝ x y = x.re * y.re + x.im * y.im := fun x y => by
    simp [Complex.inner]; ring
  have hnorm : ∀ x : ℂ, ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := fun x => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  refine ⟨A, fun x y => ?_, fun x => ?_, fun x => ?_, ⟨√M, √m⟩, ?_, ?_⟩
  · rw [hin, hin, hre, hre, him, him]; ring
  · rw [hin, hre, him, hnorm]; nlinarith [mul_nonneg (sub_nonneg.2 hmM) (sq_nonneg x.im)]
  · rw [hin, hre, him, hnorm]; nlinarith [mul_nonneg (sub_nonneg.2 hmM) (sq_nonneg x.re)]
  · intro h
    have := congrArg Complex.re h
    simp at this
    exact (Real.sqrt_pos.2 hM).ne' this
  · have sM : √M ^ 2 = M := Real.sq_sqrt hM.le
    have sm : √m ^ 2 = m := Real.sq_sqrt hm.le
    have smM : √(m * M) ^ 2 = m * M := Real.sq_sqrt (by positivity)
    have hpos : 0 < √(m * M) := Real.sqrt_pos.2 (by positivity)
    have hprod : ‖(⟨√M, √m⟩ : ℂ)‖ * ‖A ⟨√M, √m⟩‖ = √(m * M) * (m + M) := by
      rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, hnorm, hnorm, hre, him, mul_pow,
        mul_pow, mul_pow, smM]
      simp only [sM, sm]
      ring
    unfold alignment
    rw [hprod, hin, hre, him, div_eq_div_iff (by positivity) (by positivity)]
    have e : √M * (m * √M) + √m * (M * √m) = 2 * √(m * M) ^ 2 := by
      rw [smM]; linear_combination m * sM + M * sm
    simp only
    rw [e]
    ring

end Alignment

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A metric tensor at one state: an invertible, symmetric, positive way of turning directions
into covectors. -/
structure Metric (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Lower an index: a direction becomes a covector. -/
  lower : E ≃L[ℝ] Covector E
  symm' : ∀ u v, lower u v = lower v u
  pos' : ∀ u, u ≠ 0 → 0 < lower u u

/-- Raise an index. This is the Path A Fidelity determined by a Path B metric. -/
noncomputable def Metric.raise (g : Metric E) : Fidelity E := (g.lower.symm : Covector E →L[ℝ] E)

@[simp] theorem Metric.lower_raise (g : Metric E) (α : Covector E) : g.lower (g.raise α) = α :=
  g.lower.apply_symm_apply α

@[simp] theorem Metric.raise_lower (g : Metric E) (u : E) : g.raise (g.lower u) = u :=
  g.lower.symm_apply_apply u

end Metric

end ScienceOfReality
