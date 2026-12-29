import KacFiniteMomentLimitSet.ComplexGaussianExponential
import KacFiniteMomentLimitSet.FiniteGramSchur

set_option autoImplicit false

open MeasureTheory ProbabilityTheory KacLimitSet2611 KacFiniteMomentLimitSet Finset
open scoped BigOperators RealInnerProductSpace

namespace KacSecondMomentLimitSet

theorem gaussian_absolute_frame_exponential_bound
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (hX : ∀ i, AEStronglyMeasurable (X i) μ) (B : ℝ)
    (hSigned : ∀ s : ι → Bool,
      let Y := fun ω => ∑ i, (if s i = true then (1 : ℝ) else -1) * X i ω
      HasGaussianLaw Y μ ∧ (∫ ω, Y ω ∂μ) = 0 ∧ variance Y μ ≤ B * Fintype.card ι) :
    Integrable (fun ω => Real.exp (∑ i, |X i ω|)) μ ∧
      (∫ ω, Real.exp (∑ i, |X i ω|) ∂μ) ≤
        2 * (2 : ℝ) ^ Fintype.card ι * Real.exp (B * Fintype.card ι / 2) := by
  classical
  let Y (s : ι → Bool) (ω : Ω) := ∑ i, (if s i = true then (1 : ℝ) else -1) * X i ω
  have hMoment (s : ι → Bool) : Integrable (fun ω => Real.exp |Y s ω|) μ ∧
      (∫ ω, Real.exp |Y s ω| ∂μ) ≤ 2 * Real.exp (B * Fintype.card ι / 2) :=
    centered_real_gaussian_absolute_exponential_bound (hSigned s).1 (hSigned s).2.1 (hSigned s).2.2
  have hPoint (ω : Ω) : Real.exp (∑ i, |X i ω|) ≤ ∑ s : ι → Bool, Real.exp |Y s ω| := by
    let s : ι → Bool := fun i => decide (0 ≤ X i ω)
    have hSame : Y s ω = ∑ i, |X i ω| := by
      apply sum_congr rfl
      intro i _
      by_cases hi : 0 ≤ X i ω
      · simp [s, hi, abs_of_nonneg hi]
      · simp [s, hi, abs_of_neg (lt_of_not_ge hi)]
    have hTerm : Real.exp (∑ i, |X i ω|) = Real.exp |Y s ω| := by
      rw [hSame, abs_of_nonneg (sum_nonneg (fun i _ => abs_nonneg (X i ω)))]
    calc
      _ = Real.exp |Y s ω| := hTerm
      _ ≤ ∑ t : ι → Bool, Real.exp |Y t ω| :=
        single_le_sum (fun t _ => (Real.exp_pos |Y t ω|).le) (Finset.mem_univ s)
  have hEnv : Integrable (fun ω => ∑ s : ι → Bool, Real.exp |Y s ω|) μ :=
    integrable_finset_sum _ (fun s _ => (hMoment s).1)
  have hMeas : AEStronglyMeasurable (fun ω => ∑ i, |X i ω|) μ := by
    convert (Finset.aestronglyMeasurable_sum univ (fun i _ => (hX i).norm)) using 1
    funext ω
    simp only [Real.norm_eq_abs, Finset.sum_apply]
  have hInt : Integrable (fun ω => Real.exp (∑ i, |X i ω|)) μ :=
    hEnv.mono' (Real.continuous_exp.comp_aestronglyMeasurable hMeas)
      (ae_of_all _ (fun ω => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hPoint ω))
  refine ⟨hInt, (integral_mono hInt hEnv hPoint).trans ?_⟩
  rw [integral_finset_sum _ (fun s _ => (hMoment s).1)]
  calc
    _ ≤ ∑ _s : ι → Bool, 2 * Real.exp (B * Fintype.card ι / 2) := sum_le_sum (fun s _ => (hMoment s).2)
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; ring

theorem gaussian_l2_absolute_frame_exponential_bound
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (v : ι → Lp ℝ 2 μ)
    (hGaussian : ∀ c : ι → ℝ, HasGaussianLaw (fun ω => ∑ i, c i * v i ω) μ)
    (hMean : ∀ i, (∫ ω, v i ω ∂μ) = 0) (B : ℝ)
    (hRow : ∀ i, (∑ j, |⟪v i, v j⟫|) ≤ B) :
    Integrable (fun ω => Real.exp (∑ i, |v i ω|)) μ ∧
      (∫ ω, Real.exp (∑ i, |v i ω|) ∂μ) ≤
        2 * (2 : ℝ) ^ Fintype.card ι * Real.exp (B * Fintype.card ι / 2) := by
  classical
  apply gaussian_absolute_frame_exponential_bound (fun i ω => v i ω)
    (fun i => (Lp.memLp (v i)).aestronglyMeasurable) B
  intro s
  let c (i : ι) : ℝ := if s i = true then 1 else -1
  have hc (i : ι) : c i ^ 2 = 1 := by dsimp only [c]; split_ifs <;> norm_num
  refine ⟨hGaussian c, ?_, ?_⟩
  · rw [integral_finset_sum _ (fun i _ => ((Lp.memLp (v i)).integrable (by norm_num)).const_mul (c i))]
    simp only [integral_const_mul, hMean, mul_zero, sum_const_zero]
  · have hAE := l2_weighted_finset_sum_ae univ c v
    rw [← variance_congr hAE, l2_variance_eq, real_inner_self_eq_norm_sq]
    have hVar := sub_le_self (⟪(∑ i, c i • v i), (∑ i, c i • v i)⟫ : ℝ)
      (sq_nonneg (∫ ω, (∑ i, c i • v i : Lp ℝ 2 μ) ω ∂μ))
    have hSchur := finite_gram_row_schur_bound v B hRow c
    rw [real_inner_self_eq_norm_sq] at hVar
    refine (hVar.trans hSchur).trans_eq ?_
    simp only [hc, sum_const, card_univ, nsmul_eq_mul, mul_one]

end KacSecondMomentLimitSet
