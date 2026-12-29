import KacFiniteMomentLimitSet.ActualSparseRowComparison
import KacFiniteMomentLimitSet.SignedRowProbability

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory Filter Finset KacLimitSet2611
open scoped Topology BigOperators

namespace KacFiniteMomentLimitSet

theorem actual_sparse_block_gaussian_comparison
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m K N : ℕ} (hm : 0 < m) {p κ c₀ ρ ε D T a b : ℝ}
    (hp : 2 < p) (hε : 0 ≤ ε) (hT : 0 ≤ T)
    (hAt : ∀ k ≤ K, SparseGaussianUpperAt k κ c₀ ρ ε D T)
    (ha : 2 ≤ a) (hab : a ≤ b) (hLength : b - a ≤ T)
    (X : Ω → ℕ → ℝ) (hX : Measurable X)
    (G : Ω → ℤ → ℝ) (hG : MeasurePreserving G P gaussianBilateralMeasure)
    (hData : IndepFun (fun sample => fun i => revealedCoefficient ((m : ℝ) ^ (2 / (p + 2))) (X sample i)) G P) :
    ∃ E : Set Ω, MeasurableSet E ∧ P.real E ≤ 16 * (N : ℝ) * Real.exp (-D * T) ∧
      ∀ sample ∉ E, ∀ n < N, ∀ σ : ℝ, |σ| = 1 → (retainedSupport m p n (X sample)).card ≤ K →
      AnalyticOnNhd ℂ (analyticRowRemainder (X sample) (G sample) m p n σ) (closedRealTube a (b + 5) ρ) →
      (∀ z ∈ closedRealTube a (b + 5) ρ,
        ‖analyticRowRemainder (X sample) (G sample) m p n σ z‖ ≤ Real.exp (-c₀ * T ^ κ)) →
      (realRootCount (kacPolynomial (signedKacCoefficients σ (reverseKacCoefficients n (X sample))) n)
        (Icc (Real.tanh a) (Real.tanh b)) : ℝ) ≤
          (gaussianIntervalZeroCount a b (gaussianSignedBackwardCoefficients n σ (G sample)) : ℝ) + ε * T := by
  classical
  have hEach (i : Bool × Fin N) := actual_sparse_row_gaussian_comparison (n := i.2.val)
    hm hp (rowSign_abs i.1) hε hT hAt ha hab hLength X hX G hG hData
  choose E hMeas hProb hCount using hEach
  refine ⟨⋃ i, E i, MeasurableSet.iUnion hMeas, ?_, ?_⟩
  · calc
      _ ≤ ∑ i : Bool × Fin N, P.real (E i) := measureReal_iUnion_fintype_le E
      _ ≤ ∑ _i : Bool × Fin N, 8 * Real.exp (-D * T) := Finset.sum_le_sum (fun i _ => hProb i)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
        ring
  · intro sample hSample n hn σ hσ hCard hAnalytic hBound
    obtain ⟨s, hs⟩ := exists_rowSign hσ
    have hOutside : sample ∉ E (s, ⟨n, hn⟩) := fun h => hSample (Set.mem_iUnion.mpr ⟨(s, ⟨n, hn⟩), h⟩)
    have h := hCount (s, ⟨n, hn⟩) sample hOutside
    dsimp only at h
    rw [hs] at h
    exact h hCard hAnalytic hBound

theorem eventually_sparse_block_comparison_budget (D : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, (N : ℝ) + 1 ≤ 4 * Real.exp T →
      16 * (N : ℝ) * Real.exp (-(D + 2) * T) ≤ Real.exp (-D * T) := by
  filter_upwards [eventually_ge_atTop (Real.log 64), eventually_ge_atTop (0 : ℝ)] with T hLog hT
  intro N hN
  have h64 : (64 : ℝ) ≤ Real.exp T := (Real.log_le_iff_le_exp (by norm_num)).mp hLog
  calc
    _ ≤ 64 * Real.exp T * Real.exp (-(D + 2) * T) :=
      mul_le_mul_of_nonneg_right (by linarith only [hN]) (Real.exp_pos _).le
    _ ≤ Real.exp T * Real.exp T * Real.exp (-(D + 2) * T) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h64 (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

end KacFiniteMomentLimitSet
