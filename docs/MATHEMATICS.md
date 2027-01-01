# Definitions, theorems and proofs

Names in `code` are Lean names in the namespace `ScienceOfReality`. Each theorem below is verified by
Lean; the proofs here are readable summaries, and the Lean source is authoritative.
[THEOREM-INDEX.md](THEOREM-INDEX.md) lists every theorem with its exact statement.

The words Information, Will, Work, Fidelity and Value name mathematical objects, defined below. No
physical or psychological claim is made by using them.

## 1. Definitions

Let `E` be a real normed space and `E*` its space of continuous linear functionals (*covectors*).

| Term | Definition | Lean |
|---|---|---|
| Information | a point `x ∈ E` | |
| Will | a covector field `ω : E → E*` | `Covector` |
| Fidelity | a continuous linear operator `K(x) : E* → E` at each state | `Fidelity` |
| Power | `P_K(α) = α(K α)` | `power` |
| Law of motion | `x'(t) = K(x(t)) ω(x(t))` for all `t` | `FollowsLaw` |
| Work | `∫_a^b ω(x(t))(x'(t)) dt` | `work` |
| Value | `V : E → ℝ` with derivative `dV = ω` everywhere | `HasValue` |
| Metric | an invertible `g : E → E*`, symmetric, with `g(u)(u) > 0` for `u ≠ 0` | `Metric` |
| Alignment | `⟨w, v⟩ / (‖w‖‖v‖)` in an inner product space | `alignment` |

`K` is **symmetric** if `α(Kβ) = β(Kα)`, **antisymmetric** if `α(Kβ) = -β(Kα)`, **positive** if
`P_K(α) > 0` for all `α ≠ 0`, and **nonnegative** if `P_K(α) ≥ 0` (`IsSymm`, `IsSkew`, `IsPos`,
`IsNonneg`). Positivity does not include symmetry.

**Path A**, the *operator formulation*, uses the covector field `ω` and the operator `K`. **Path B**, the
*metric formulation*, uses a metric `g` and the vector field `w = g⁻¹ω`, with law `x' = w(x)`.
**Path C** is the correspondence between them. A *system* is a pair `(K, ω)`.
An **event** is a pair `(ω, v)` of a covector and a realized velocity.

**Scope.** `E` is a vector space, that is, one chart rather than a general manifold. "(fin)" marks
results that assume finite dimension. A *reference* metric means any one chosen metric on `E`.

## 2. Path A

**Theorem 2.1** (`isSkew_iff_power_eq_zero`). `K` is antisymmetric iff `P_K = 0`.
*Proof.* Antisymmetry gives `α(Kα) = -α(Kα)`. Conversely expand `P_K(α+β) = 0`. ∎

**Theorem 2.2** (`existsUnique_symm_add_skew`). On a real Hilbert space every `K` is uniquely `S + J`
with `S` symmetric and `J` antisymmetric.
*Proof.* The Riesz map and the adjoint give a transpose `T` with `α(Tβ) = β(Kα)`. Take `S = (K+T)/2`,
`J = (K-T)/2`. If `K = S + J` is any such splitting then `T = S - J`, which determines both. ∎

**Theorem 2.3, Value-Work** (`work_eq_value_add_circulation`). Let `ω = dV + ρ`, let `x` be
differentiable, and let both integrands be integrable on `[a,b]`. Then
`Work(ω) = V(x(b)) - V(x(a)) + Work(ρ)`.
*Proof.* `(V∘x)' = (ω-ρ)(x')` by the chain rule; integrate. ∎

**Theorem 2.4, Stillness** (`stillness`). Let `ω = dV`, let every `K(x)` be positive, and let `x` follow
the law. If `x(a) = x(b)`, then `x` is constant on `[a,b]`.
*Proof.* `(V∘x)' = P_K(ω) ≥ 0`, so `V∘x` is monotone. Its end values agree, so it is constant and the
power vanishes on `[a,b)`. Positivity gives `ω(x(t)) = 0`, hence `x' = 0`. ∎

**Theorem 2.5** (`no_value_of_cycle`). If every `K(x)` is positive and some history returns to its start
after moving, then `ω` has no Value. *Proof.* Contrapositive of 2.4. ∎

## 3. Path B

Here `H` is a real inner product space and `A : H → H` is continuous and linear. Strengths between
`m` and `M` means `m‖x‖² ≤ ⟨Ax,x⟩ ≤ M‖x‖²` for all `x`.

**Theorem 3.1, Rigidity** (`perfect_alignment_iff`). If `H ≠ 0`: `w` and `Aw` have alignment 1 for every
`w ≠ 0` iff `A = c·id` with `c > 0`.
*Proof.* Equality in Cauchy-Schwarz makes every `w` an eigenvector with positive eigenvalue. Comparing
`w`, `x₀` and `w + x₀` shows that the eigenvalues agree. ∎

**Theorem 3.2, Fidelity bound** (`alignment_ge`). If `A` is symmetric with strengths between `m > 0` and
`M`, then for `w ≠ 0` the alignment of `w` and `Aw` is at least `2√(mM)/(m+M)`.
*Proof.* `B = A - m` is symmetric with `0 ≤ B ≤ c = M - m`. Evaluating `⟨B(x - Bx/c), x - Bx/c⟩ ≥ 0`
gives `‖Bx‖² ≤ c⟨Bx,x⟩`, that is, `‖Ax‖² + mM‖x‖² ≤ (m+M)⟨Ax,x⟩`. The left side is at least
`2√(mM)‖Ax‖‖x‖`. ∎

**Theorem 3.3, Sharpness** (`alignment_bound_sharp`). For `0 < m ≤ M` the bound is attained.
*Proof.* `A = diag(m, M)` on the plane and `w = (√M, √m)`. ∎

**Theorem 3.4, Price of absorption** (`absorption_price`). Under 3.2, with `φ` the alignment of `w` and
`Aw`: `m ≤ φ²M`. *Proof.* `2√(mM)/(m+M) ≥ √(mM)/M`; square. ∎

**Theorem 3.5, Misalignment budget** (`misalignment_budget`). Under 3.2, if also `⟨Jx,x⟩ = 0` and
`‖Jx‖ ≤ j‖x‖`, the alignment `φ` of `w` and `(A+J)w` satisfies `1/φ ≤ (m+M)/(2√(mM)) + j/m`.
*Proof.* `⟨w,(A+J)w⟩ = ⟨w,Aw⟩` and `‖(A+J)w‖ ≤ ‖Aw‖ + j‖w‖`; apply 3.2 and `⟨Aw,w⟩ ≥ m‖w‖²`. ∎

## 4. Path C: correspondence

If `g` is a metric, `g⁻¹` is a symmetric positive Fidelity, and `g(g⁻¹α)(v) = α(v)`, so Work agrees
(`Metric.raise_isSymm`, `Metric.raise_isPos`, `work_dictionary`). An invertible symmetric positive
Fidelity is the inverse of a metric (`Metric.ofFidelity`).

**Construction** (`absorb`). Given a Fidelity `G` and an event with `p = ω(v) ≠ 0`, set
`α̃ = α - (α(v)/p) ω` and let `K` be the operator with

  `β(Kα) = β̃(G α̃) + α(v)β(v)/p`.

Then `Kω = v`. If `G` is symmetric, so is `K`. If `G` is positive and `p > 0`, `K` is positive: when
`α(v) = 0` the first term is `P_G(α)`, and otherwise the second term is positive.

**Theorem 4.1, Event trichotomy** (`event_trichotomy`). Suppose `E` has a symmetric positive Fidelity.
For an event with `ω ≠ 0`: if `ω(v) > 0`, some symmetric positive `K` has `Kω = v`; if `ω(v) = 0`, some
antisymmetric `K` has `Kω = v`; if `ω(v) < 0`, some symmetric positive `K` has `Kω = -v`.
The first two are equivalences (`metric_event_iff`, `skew_event_iff`).
*Proof.* Use `absorb` for nonzero Work. For `ω(v) = 0` choose `u` with `ω(u) = 1` and set
`Kα = α(u)v - α(v)u`. ∎

**Theorem 4.2, Representation** (fin, `metric_representable_iff`). Given a reference metric, a velocity
field `v` equals `g(x)⁻¹ω(x)` for some field of metrics `g` iff at each `x` either `ω(v) > 0`, or
`ω = 0` and `v = 0`.
*Proof.* Necessity is positivity. For sufficiency use `absorb`; in finite dimension a positive operator
is injective, hence invertible. Use the reference metric where `ω = 0`. ∎

**Theorem 4.3, Convergence** (fin, `pathA_is_pathB`). Given a reference metric, a field of positive
Fidelities `K` (not necessarily symmetric) and a Will `ω`, there is a field of metrics with
`g⁻¹ω = Kω` everywhere, so the two laws have exactly the same histories.
*Proof.* `ω(Kω) > 0` wherever `ω ≠ 0`; apply 4.2. ∎

**Theorem 4.4, Separation** (fin, `universal_metric_iff`). There is a metric `g` with `g⁻¹α = Kα` for
*every* covector `α` iff `K` is symmetric and positive.

**Theorem 4.5, Obstruction** (`not_metric_of_zero_power`). If `ω(x) ≠ 0` and `P_{K(x)}(ω(x)) = 0` at some
`x`, no field of metrics satisfies `g⁻¹ω = Kω`.

**Theorem 4.6, Smoothness** (`absorb_contDiffOn`). If `ω` and `v` are `Cⁿ`, the `absorb` field built on a
fixed `G` is `Cⁿ` on the set where `ω(v) > 0`.

**Theorem 4.7, Motion does not determine Work** (`same_history_different_work`). On the plane there are
two systems with the same velocity field and the same closed history `z(t) = e^{it}` whose Work over
`[0, 2π]` is `0` and `2π`.
*Proof.* Let `ω₁(z) = ⟨z,·⟩` with `K₁` the quarter turn, and `ω₂(z) = ⟨iz,·⟩` with `K₂` the identity
pairing. Both give `z' = iz`; the powers are `0` and `|z|² = 1`. ∎

*Reading.* For a prescribed Will, positive Path A systems are Path B systems. The metric found depends on
the Will, and when the Will is free the antisymmetric part of `K` is exactly what no metric reproduces.

## 5. Dynamic Fidelity

**Scalar law** (`DynamicLaw`). `x' = k G(x)ω(x)` and `k' = η ω(x)(x')`, with `k(t)` real.

**Theorem 5.1** (`fidelity_value_conserved`). If `ω = dV`, then `k - ηV(x)` is constant.
*Proof.* Its derivative is `η ω(x') - η ω(x') = 0`. ∎
Consequences: if `η < 0` and `k(b) ≥ 0`, then `V(x(b)) - V(x(a)) ≤ k(a)/|η|` (`fatigue_bound`); if
`η ≥ 0` and `V ≤ V_max`, then `k(b) ≤ k(a) + η(V_max - V(x(a)))` (`learning_bound`).

**Theorem 5.2** (`fidelity_change_eq_work`). If `ω` and `G` are continuous, `k(b) - k(a) = η·Work`.
So with `η > 0` and positive Work, `k(a) < k(b)`, even if `x(a) = x(b)` (`fidelity_arrow`).

**Tensor law** (`TensorLearning`, `LearnsAt`). `K' = η v⊗v`, where `(v⊗v)α = α(v)v` and `v = Kω`.

**Theorem 5.3, Duality** (fin, `metric_learning_linear`). At a time when the tensor law holds and `K` is
symmetric and positive, `g = K⁻¹` satisfies `g' = -η ω⊗ω`.
*Proof.* `g' = -gK'g`. Since `gv = ω` and, by symmetry, `(gu)(v) = ω(u)`, this equals `-η ω(u)ω`. ∎

**Theorem 5.4, Exact solution** (fin, `metric_learning_integral`). If the hypotheses of 5.3 hold on
`[0,T]` and `ω` is continuous there, `g_T(u,u) = g_0(u,u) - η∫_0^T ω_t(u)² dt`.

**Theorem 5.5, Learning budget** (fin, `learning_budget`). If also `η > 0` and `u ≠ 0`, then
`∫_0^T ω_t(u)² dt < g_0(u,u)/η`. *Proof.* `g_T(u,u) > 0` in 5.4. ∎

**Theorem 5.6, Converse** (fin, `learnsAt_of_metric`). If `g' = -η ω⊗ω` at `t`, with `g(t)` symmetric and
invertible, then `K = g⁻¹` satisfies the tensor law at `t`.

**Theorem 5.7, Lock-in** (`learning_locks_direction`). Under the tensor law for all time with constant
Will `α`, `v(t) = c(t)v(0)` with `c(t) > 0`.
*Proof.* `v' = η α(v) v`. With `A' = η α(v)`, `A(0) = 0`, the product `e^{-A}v` is constant. ∎

**Theorem 5.8, Singularity** (`learning_singularity`). For `η > 0` and constant Will `α`, no solution of
the tensor law on all of `ℝ` has `α(v(0)) > 0`.
*Proof.* `p = α(v)` satisfies `p' = ηp²`, so `1/p + ηt` is constant for `t ≥ 0`. At `t = 1/(ηp(0))` this
forces `1/p(t) = 0`, which is impossible. ∎

## 6. Several Wills

Wills `ω_i` act on one state; `i` is credited with `ω_i(K Σ_j ω_j)` (`share`).

**Theorem 6.1, Exchange** (`sum_transfer_eq_zero`). If `J` is antisymmetric, the transfers `ω_i(Jω_j)` are
pairwise opposite and sum to zero. *Proof.* The sum is `P_J(Σω_i) = 0`. ∎

**Theorem 6.2, Interference** (`interference_sq_le`). For `S` symmetric and nonnegative,
`P_S(α+β) = P_S(α) + P_S(β) + 2α(Sβ)` and `α(Sβ)² ≤ P_S(α)P_S(β)`.
*Proof.* `t ↦ P_S(α + tβ) ≥ 0` has nonpositive discriminant. ∎

## 7. Discrete time

`α` is a *discrete Will* for `V` from `x` to `y` if `α(y-x) = V(y) - V(x)` (`IsDiscreteWill`).

**Theorem 7.1** (`discrete_value_change`). If `y = x + hKα` with such an `α`, then
`V(y) - V(x) = h P_K(α)` exactly, for any `h`. For `V(x) = B(x,x)/2` with `B` symmetric, the covector
`B((x+y)/2)` is a discrete Will (`midpoint_isDiscreteWill`).

**Theorem 7.2, Discrete stillness** (`discrete_stillness`). With `h > 0`, positive `K_n` and discrete
Wills, a chain of steps that returns to its start never moved.

**Theorem 7.3, Euler drift** (`euler_drift`). For `z_{n+1} = z_n + h i z_n`, `|z_n|² = (1+h²)ⁿ|z_0|²`.

## 8. The hypotheses can be met

`Witnesses.lean` and `TwoRotations.lean` give explicit examples: a metric on the plane, a positive
Fidelity that is not symmetric, a nonconstant global solution of the scalar law, and a solution of the
tensor law for `t < 1` with strength `1/(1-t)`.

## 9. Related work

Much of the underlying mathematics is known and is not claimed as new.

- Theorem 4.3 is closely related to T. Bárta, R. Chill and E. Fašangová, *Every ordinary differential
  equation with a strict Lyapunov function is a gradient system*, Monatsh. Math. 166 (2012), 57-72
  ([doi](https://doi.org/10.1007/s00605-011-0322-4)).
- `absorb` is the BFGS update, and `ω(v) > 0` is its curvature condition
  ([lecture notes](https://www.stat.cmu.edu/~ryantibs/convexopt-F16/lectures/quasi-newton.pdf)).
- Theorems 3.2 and 3.3 are the first-antieigenvalue form of the Kantorovich inequality
  ([overview](https://en.wikipedia.org/wiki/Antieigenvalue_theory)).
- Symmetric plus antisymmetric dynamics appear in metriplectic and GENERIC systems
  ([example](https://arxiv.org/abs/2410.11558)).
- Section 7 follows the idea of discrete gradient methods (McLachlan, Quispel, Robidoux;
  [paper](https://arxiv.org/abs/math-ph/9805021)).
- Linearizing a Riccati equation by inversion, as in 5.3, is a standard technique.

Novelty has **not** been established for any result. This list comes from a brief search, not a
systematic review.

## 10. Not proved

1. Smoothness of the metric field in 4.3 through states where `ω = 0`.
2. Versions on general manifolds, or a formal Hodge decomposition of Will.
3. That the least ratio `M/m` for a metric explaining an event at angle `θ` is `((1+sin θ)/cos θ)²`. The
   lower bound follows from 3.2 by algebra; attainment is not formalized. `absorb` does not attain it.
4. Any probabilistic statement about randomly varied Wills. Experiment 7 and the deterministic lemma
   `even_learning_amplifies` are suggestive only.
5. Whether adding decay, such as `K' = η v⊗v - λ(K - K₀)`, prevents the singularity of 5.8.
