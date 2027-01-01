import ScienceOfReality.PathA

/-!
# Every Fidelity splits uniquely into a working part and a deflecting part
-/

namespace ScienceOfReality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The transpose of a Fidelity, built with the Riesz representation. -/
theorem exists_transpose (K : Fidelity H) :
    ∃ T : Fidelity H, ∀ α β : Covector H, α (T β) = β (K α) := by
  let R : H →L[ℝ] Covector H := LinearMap.mkContinuous
    { toFun := fun u => InnerProductSpace.toDual ℝ H u
      map_add' := fun u v => map_add _ u v
      map_smul' := fun c u => by ext; simp } 1 (fun u => by simp)
  let R' : Covector H →L[ℝ] H := LinearMap.mkContinuous
    { toFun := fun α => (InnerProductSpace.toDual ℝ H).symm α
      map_add' := fun u v => map_add _ u v
      map_smul' := fun c u => by simp } 1 (fun u => by simp)
  have hR' : ∀ (α : Covector H) (u : H), inner ℝ (R' α) u = α u := fun α u =>
    InnerProductSpace.toDual_symm_apply
  have hRR' : ∀ α, R (R' α) = α := fun α => (InnerProductSpace.toDual ℝ H).apply_symm_apply α
  refine ⟨(ContinuousLinearMap.adjoint (K.comp R)).comp R', fun α β => ?_⟩
  rw [← hR' α, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.comp_apply, hRR', real_inner_comm, hR']

/-- **Decomposition theorem.** Every Fidelity is uniquely the sum of a symmetric part, which does
all of the Work, and an antisymmetric part, which does none. -/
theorem existsUnique_symm_add_skew (K : Fidelity H) :
    ∃! p : Fidelity H × Fidelity H, IsSymm p.1 ∧ IsSkew p.2 ∧ K = p.1 + p.2 := by
  obtain ⟨T, hT⟩ := exists_transpose K
  refine ⟨((1 / 2 : ℝ) • (K + T), (1 / 2 : ℝ) • (K - T)), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro α β
    simp [hT]
    ring
  · intro α β
    simp [hT]
    ring
  · ext α
    simp
    module
  · rintro ⟨S, J⟩ ⟨hS, hJ, hK⟩
    simp only at hS hJ hK
    have hTS : T = S - J := by
      ext β
      refine (InnerProductSpace.toDual ℝ H).symm.surjective.forall.2 ?_ |> ext_inner_left ℝ
      intro α
      rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply, hT, hK]
      have h1 := hS α β
      have h2 := hJ α β
      simp
      linarith
    rw [hTS, hK]
    ext α <;> simp <;> module

end ScienceOfReality
