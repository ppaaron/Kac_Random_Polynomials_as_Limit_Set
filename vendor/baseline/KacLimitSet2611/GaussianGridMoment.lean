import KacLimitSet2611.GaussianSignGrid
import KacLimitSet2611.GaussianZeroExponentialMoments

/-! Products of Gaussian zero counts are limits of finite sums of joint sign-change probabilities. -/

open MeasureTheory Filter Set
open scoped Topology BigOperators

namespace KacLimitSet2611

def gaussianGridCellChangeEvent {ι : Type*} (a b : ι → ℝ) (m : ℕ)
    (j : ι → Fin (m+1)) : Set (ℕ → ℝ) :=
  {ω | ∀ i, gaussianRegularProcess (gaussianGridPoint (a i) (b i) m (j i).val) ω *
    gaussianRegularProcess (gaussianGridPoint (a i) (b i) m ((j i).val+1)) ω < 0}

theorem measurableSet_gaussianGridCellChangeEvent {ι : Type*} [Fintype ι] (a b : ι → ℝ) (m : ℕ)
    (j : ι → Fin (m+1)) : MeasurableSet (gaussianGridCellChangeEvent a b m j) := by
  let s (i : ι) := {ω | gaussianRegularProcess (gaussianGridPoint (a i) (b i) m (j i).val) ω *
    gaussianRegularProcess (gaussianGridPoint (a i) (b i) m ((j i).val+1)) ω < 0}
  rw [show gaussianGridCellChangeEvent a b m j = ⋂ i, s i from by ext ω; simp [s,gaussianGridCellChangeEvent]]
  exact MeasurableSet.iInter (fun _ => measurableSet_lt
    ((measurable_gaussianRegularProcess _).mul (measurable_gaussianRegularProcess _)) measurable_const)

theorem integral_gaussianGridSignCount_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (m : ℕ) :
    (∫ ω, ∏ i, (gaussianGridSignCount (a i) (b i) m ω : ℝ) ∂gaussianCoefficientMeasure) =
      ∑ j : ι → Fin (m+1), gaussianCoefficientMeasure.real (gaussianGridCellChangeEvent a b m j) := by
  classical
  let s (i : ι) (j : ℕ) := {ω | gaussianRegularProcess (gaussianGridPoint (a i) (b i) m j) ω *
    gaussianRegularProcess (gaussianGridPoint (a i) (b i) m (j+1)) ω < 0}
  let F (i : ι) (j : ℕ) := (s i j).indicator (fun _ => (1 : ℝ))
  have hcount (ω : ℕ → ℝ) (i : ι) :
      (gaussianGridSignCount (a i) (b i) m ω : ℝ) = ∑ j : Fin (m+1), F i j.val ω := by
    rw [gaussianGridSignCount, Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun j => F i j ω) (m+1)]
    apply Finset.sum_congr rfl
    intro j _
    change ((if ω ∈ s i j then 1 else 0 : ℕ) : ℝ) = (s i j).indicator (fun _ => (1 : ℝ)) ω
    by_cases h : ω ∈ s i j
    · rw [if_pos h, Nat.cast_one, indicator_of_mem h]
    · rw [if_neg h, Nat.cast_zero, indicator_of_notMem h]
  have hproduct (ω : ℕ → ℝ) (j : ι → Fin (m+1)) :
      (∏ i, F i (j i).val ω) = (gaussianGridCellChangeEvent a b m j).indicator (fun _ => (1 : ℝ)) ω := by
    by_cases ht : ω ∈ gaussianGridCellChangeEvent a b m j
    · rw [indicator_of_mem ht]
      exact Finset.prod_eq_one (fun i _ => indicator_of_mem (show ω ∈ s i (j i).val from ht i) _)
    · rw [indicator_of_notMem ht]
      obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, ω ∈ s i (j i).val from ht)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)
  simp_rw [hcount, Fintype.prod_sum, hproduct]
  rw [integral_finset_sum _ (fun j _ =>
    (integrable_const (1 : ℝ)).indicator (measurableSet_gaussianGridCellChangeEvent a b m j))]
  exact Finset.sum_congr rfl (fun j _ => integral_indicator_one (measurableSet_gaussianGridCellChangeEvent a b m j))

private theorem integrable_gaussianZeroCount_pow (L : ℝ) (k : ℕ) :
    Integrable (fun ω => (gaussianZeroCount L ω)^k) gaussianCoefficientMeasure := by
  have hm : Measurable (fun ω => (gaussianZeroCount L ω)^k) :=
    (measurable_gaussianZeroCount L).pow_const k
  have hi := (integrable_exp_gaussianZeroCount L 1).const_mul (k.factorial : ℝ)
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards with ω
  have hn := gaussianZeroCount_nonneg L ω
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hn _), one_mul]
  exact ((div_le_iff₀ (by exact_mod_cast Nat.factorial_pos k)).mp
    (Real.pow_div_factorial_le_exp (gaussianZeroCount L ω) hn k)).trans_eq (mul_comm _ _)

theorem tendsto_gaussianGrid_joint_probability_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (L : ℝ) (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i) (hb : ∀ i, b i ≤ L) :
    Tendsto (fun m => ∑ j : ι → Fin (m+1), gaussianCoefficientMeasure.real (gaussianGridCellChangeEvent a b m j))
      atTop (𝓝 (∫ ω, ∏ i, (gaussianIntervalZeroCount (a i) (b i) ω : ℝ) ∂gaussianCoefficientMeasure)) := by
  simp_rw [← integral_gaussianGridSignCount_product]
  let k := Fintype.card ι
  refine tendsto_integral_of_dominated_convergence (fun ω => (gaussianZeroCount L ω)^k)
    (fun m => ?_) (integrable_gaussianZeroCount_pow L k) (fun m => ?_) ?_
  · exact (Finset.measurable_prod _ (fun i _ =>
      Measurable.comp (g := fun n : ℕ => (n : ℝ)) Measurable.of_discrete
        (measurable_gaussianGridSignCount (a i) (b i) m))).aestronglyMeasurable
  · have hle : ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ i,
        gaussianGridSignCount (a i) (b i) m ω ≤ gaussianIntervalZeroCount (a i) (b i) ω :=
      ae_all_iff.mpr (fun i => (gaussianGridSignCount_le_zeroCount_ae (hab i).le).mono (fun _ h => h m))
    filter_upwards [hle] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg (fun _ _ => by positivity))]
    have hp := Finset.prod_le_prod (s := (Finset.univ : Finset ι))
      (fun i _ => Nat.cast_nonneg (α := ℝ) (gaussianGridSignCount (a i) (b i) m ω))
      (fun i _ => show (gaussianGridSignCount (a i) (b i) m ω : ℝ) ≤ gaussianZeroCount L ω by
        change (gaussianGridSignCount (a i) (b i) m ω : ℝ) ≤ (gaussianIntervalZeroCount 0 L ω : ℝ)
        exact_mod_cast (hω i).trans (gaussianIntervalZeroCount_mono (ha i) (hb i) ω))
    simpa only [Finset.prod_const, Finset.card_univ, k] using hp
  · have hlim : ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ i, ∀ᶠ m in atTop,
        gaussianGridSignCount (a i) (b i) m ω = gaussianIntervalZeroCount (a i) (b i) ω :=
      ae_all_iff.mpr (fun i => gaussianGridSignCount_eventually_eq_ae (hab i))
    filter_upwards [hlim] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [(Finset.eventually_all (Finset.univ : Finset ι)).mpr
      (fun i _ => hω i)] with m hm
    exact Finset.prod_congr rfl (fun i hi => by rw [hm i hi])

end KacLimitSet2611
