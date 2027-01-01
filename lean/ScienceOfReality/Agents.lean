import ScienceOfReality.PathA

/-!
# Several Wills acting on one state

Several Wills act on one shared state. They add, and Fidelity realizes the total.
-/

namespace ScienceOfReality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]

/-- Work rate credited to Will `i` while the collective Will is being realized. -/
def share (K : Fidelity E) (ω : ι → Covector E) (i : ι) : ℝ := ω i (K (∑ j, ω j))

/-- Work rate passed to `i` from `j` through the deflecting part of Fidelity. -/
def transfer (J : Fidelity E) (ω : ι → Covector E) (i j : ι) : ℝ := ω i (J (ω j))

/-- Individual shares add up to the collective Work. -/
theorem sum_share (K : Fidelity E) (ω : ι → Covector E) :
    ∑ i, share K ω i = power K (∑ i, ω i) := by
  simp only [share, power, _root_.sum_apply]

/-- Each share is a symmetric contribution plus the net transfer from the others. -/
theorem share_add (S J : Fidelity E) (ω : ι → Covector E) (i : ι) :
    share (S + J) ω i = share S ω i + ∑ j, transfer J ω i j := by
  simp [share, transfer, Finset.sum_add_distrib]

omit [Fintype ι] in
/-- What `i` receives from `j`, `j` gives up. -/
theorem transfer_antisymm {J : Fidelity E} (hJ : IsSkew J) (ω : ι → Covector E) (i j : ι) :
    transfer J ω i j = -transfer J ω j i := hJ _ _

/-- **Exchange theorem.** Antisymmetric Fidelity creates no collective Work, but redistributes it:
all transfers between Wills sum to zero. -/
theorem sum_transfer_eq_zero {J : Fidelity E} (hJ : IsSkew J) (ω : ι → Covector E) :
    ∑ i, ∑ j, transfer J ω i j = 0 := by
  have h := (isSkew_iff_power_eq_zero J).1 hJ (∑ i, ω i)
  rw [← sum_share] at h
  simpa [share, transfer] using h

/-- Two Wills interfere: joint Work is the separate Works plus twice their interaction. -/
theorem power_interference {S : Fidelity E} (hS : IsSymm S) (α β : Covector E) :
    power S (α + β) = power S α + power S β + 2 * α (S β) := by
  have h := hS α β
  simp only [power, map_add, _root_.add_apply]
  linarith

/-- **Interference bound.** Interaction is at most the geometric mean of the separate Works. -/
theorem interference_sq_le {S : Fidelity E} (hS : IsSymm S) (hp : IsNonneg S) (α β : Covector E) :
    (α (S β)) ^ 2 ≤ power S α * power S β := by
  have h : ∀ t : ℝ, 0 ≤ power S β * (t * t) + (2 * α (S β)) * t + power S α := by
    intro t
    have h1 := hp (α + t • β)
    rw [power_interference hS] at h1
    have h2 : power S (t • β) = t * t * power S β := by simp [power]; ring
    have h3 : α (S (t • β)) = t * α (S β) := by simp
    rw [h2, h3] at h1
    linarith
  have hd := discrim_le_zero h
  unfold discrim at hd
  nlinarith

end ScienceOfReality
