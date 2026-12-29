import KacFiniteMomentLimitSet.GaussianCoreStatistic

set_option autoImplicit false

open Set KacLimitSet2611

namespace KacFiniteMomentLimitSet

theorem gaussian_interval_count_le_window_edges (ξ : ℕ → ℝ)
    {a b a' b' v R U : ℝ} (ha : 0 ≤ a) (ha' : a' ≤ v)
    (hb : b ≤ U) (hb' : R ≤ b') :
    gaussianIntervalZeroCount a b ξ ≤ gaussianIntervalZeroCount a' b' ξ +
      (gaussianIntervalZeroCount 0 v ξ + gaussianIntervalZeroCount R U ξ) := by
  let A := {x | x ∈ Icc a b ∧ gaussianRegularProcess x ξ = 0}
  let B := {x | x ∈ Icc a' b' ∧ gaussianRegularProcess x ξ = 0}
  let L := {x | x ∈ Icc 0 v ∧ gaussianRegularProcess x ξ = 0}
  let H := {x | x ∈ Icc R U ∧ gaussianRegularProcess x ξ = 0}
  have hSub : A ⊆ B ∪ (L ∪ H) := by
    rintro x ⟨hx, hz⟩
    by_cases hLeft : x ≤ v
    · exact Or.inr (Or.inl ⟨⟨ha.trans hx.1, hLeft⟩, hz⟩)
    by_cases hRight : x ≤ b'
    · exact Or.inl ⟨⟨ha'.trans (le_of_not_ge hLeft), hRight⟩, hz⟩
    · exact Or.inr (Or.inr ⟨⟨hb'.trans (le_of_not_ge hRight), hx.2.trans hb⟩, hz⟩)
  have hFin : (B ∪ (L ∪ H)).Finite :=
    (gaussianIntervalZeroCount_finite a' b' ξ).union
      ((gaussianIntervalZeroCount_finite 0 v ξ).union (gaussianIntervalZeroCount_finite R U ξ))
  exact (Set.ncard_le_ncard hSub hFin).trans ((Set.ncard_union_le B (L ∪ H)).trans
    (Nat.add_le_add_left (Set.ncard_union_le L H) _))

theorem abs_gaussian_interval_count_sub_le_edges (ξ : ℕ → ℝ)
    {a₁ b₁ a₂ b₂ v R U : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₁v : a₁ ≤ v) (ha₂v : a₂ ≤ v)
    (hRb₁ : R ≤ b₁) (hRb₂ : R ≤ b₂) (hb₁U : b₁ ≤ U) (hb₂U : b₂ ≤ U) :
    |(gaussianIntervalZeroCount a₁ b₁ ξ : ℝ) - (gaussianIntervalZeroCount a₂ b₂ ξ : ℝ)| ≤
      (gaussianIntervalZeroCount 0 v ξ : ℝ) + (gaussianIntervalZeroCount R U ξ : ℝ) := by
  have h₁ := Nat.cast_le (α := ℝ).mpr (gaussian_interval_count_le_window_edges ξ ha₁ ha₂v hb₁U hRb₂)
  have h₂ := Nat.cast_le (α := ℝ).mpr (gaussian_interval_count_le_window_edges ξ ha₂ ha₁v hb₂U hRb₁)
  push_cast at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

theorem abs_gaussianSignedCoreCount_sub_le_edges (g : ℤ → ℝ) (n : ℕ)
    {a₁ b₁ a₂ b₂ v R U : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₁v : a₁ ≤ v) (ha₂v : a₂ ≤ v)
    (hRb₁ : R ≤ b₁) (hRb₂ : R ≤ b₂) (hb₁U : b₁ ≤ U) (hb₂U : b₂ ≤ U) :
    |gaussianSignedCoreCount a₁ b₁ n g - gaussianSignedCoreCount a₂ b₂ n g| ≤
      gaussianSignedCoreCount 0 v n g + gaussianSignedCoreCount R U n g := by
  have hPos := abs_gaussian_interval_count_sub_le_edges (gaussianSignedBackwardCoefficients n 1 g)
    ha₁ ha₂ ha₁v ha₂v hRb₁ hRb₂ hb₁U hb₂U
  have hNeg := abs_gaussian_interval_count_sub_le_edges (gaussianSignedBackwardCoefficients n (-1) g)
    ha₁ ha₂ ha₁v ha₂v hRb₁ hRb₂ hb₁U hb₂U
  dsimp only [gaussianSignedCoreCount] at *
  have hTriangle := abs_add_le
    ((gaussianIntervalZeroCount a₁ b₁ (gaussianSignedBackwardCoefficients n 1 g) : ℝ) -
      (gaussianIntervalZeroCount a₂ b₂ (gaussianSignedBackwardCoefficients n 1 g) : ℝ))
    ((gaussianIntervalZeroCount a₁ b₁ (gaussianSignedBackwardCoefficients n (-1) g) : ℝ) -
      (gaussianIntervalZeroCount a₂ b₂ (gaussianSignedBackwardCoefficients n (-1) g) : ℝ))
  have hEq : (gaussianIntervalZeroCount a₁ b₁ (gaussianSignedBackwardCoefficients n 1 g) : ℝ) +
      (gaussianIntervalZeroCount a₁ b₁ (gaussianSignedBackwardCoefficients n (-1) g) : ℝ) -
      ((gaussianIntervalZeroCount a₂ b₂ (gaussianSignedBackwardCoefficients n 1 g) : ℝ) +
        (gaussianIntervalZeroCount a₂ b₂ (gaussianSignedBackwardCoefficients n (-1) g) : ℝ)) =
      ((gaussianIntervalZeroCount a₁ b₁ (gaussianSignedBackwardCoefficients n 1 g) : ℝ) -
        (gaussianIntervalZeroCount a₂ b₂ (gaussianSignedBackwardCoefficients n 1 g) : ℝ)) +
      ((gaussianIntervalZeroCount a₁ b₁ (gaussianSignedBackwardCoefficients n (-1) g) : ℝ) -
        (gaussianIntervalZeroCount a₂ b₂ (gaussianSignedBackwardCoefficients n (-1) g) : ℝ)) := by ring
  rw [hEq]
  exact hTriangle.trans (by linarith only [hPos, hNeg])

end KacFiniteMomentLimitSet
