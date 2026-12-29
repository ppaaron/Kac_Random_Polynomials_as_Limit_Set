import KacChapterSeven.CoreStability
import KacLimitSet2611.GaussianSquareRootPrefix
import KacLimitSet2611.KacForwardC1Comparison

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def RootPrefix (n : ℕ) (g : Path) :=
  ∀ k ≤ n+1, |∑ j ∈ Finset.range k, g j| ≤ (6*logHorizon n)*Real.sqrt ((k:ℝ)+1)

theorem rootPrefix_of_good {n : ℕ} {g : Path} (h : g ∉ gaussianSquareRootPrefixBad n) :
    RootPrefix n g := by
  intro k hk
  have hk' : k < n+2 := by omega
  have hle : |gaussianNormalizedPrefix k k g| ≤ 6*Real.log ((n:ℝ)+1) :=
    not_lt.mp (fun hh => h (mem_iUnion.mpr ⟨⟨k,hk'⟩,hh⟩))
  rw [gaussianNormalizedPrefix_eq,←Finset.sum_div,abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hle
  apply ((div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mp hle).trans
  unfold logHorizon
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (by linarith)) (by norm_num)) (by positivity)

def SeriesGood (m : ℕ) (g : Path) :=
  (∀ j : ℕ, |g j| ≤ ((m:ℝ)+1)*((j:ℝ)+1)) ∧
    (fun t => gaussianRegularProcess t g) = kacSechPowerSeries g

theorem core_gaussian_good {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∃ F : Set Path, gaussianCoefficientMeasure.real F ≤ δ ∧
      ∀ g ∉ F, RootPrefix n g ∧ SeriesGood (m n) g := by
  let E : Set Path := {g | ¬ ∀ t, gaussianRegularProcess t g = kacSechPowerSeries g t}
  have he : gaussianCoefficientMeasure.real E = 0 := by
    rw [Measure.real,show gaussianCoefficientMeasure E = 0 from
      ae_iff.mp gaussianRegularProcess_powerSeries_ae,ENNReal.toReal_zero]
  filter_upwards [summable_gaussianSquareRootPrefixBad.tendsto_atTop_zero.eventually
      (ge_mem_nhds (half_pos hd)),
    (summable_gaussianFiniteCoefficientEnvelopeBad.tendsto_atTop_zero.comp hm).eventually
      (ge_mem_nhds (half_pos hd))] with n hs ht
  refine ⟨gaussianSquareRootPrefixBad n ∪ gaussianFiniteCoefficientEnvelopeBad (m n) ∪ E,?_,?_⟩
  · apply (measureReal_union_le _ _).trans
    rw [he,add_zero]
    apply (measureReal_union_le _ _).trans
    exact (add_le_add hs ht).trans (le_of_eq (add_halves _))
  · intro g hg
    refine ⟨rootPrefix_of_good (fun h => hg (Or.inl (Or.inl h))),?_,?_⟩
    · exact fun j => le_of_not_gt (fun h => hg (Or.inl (Or.inr ⟨j,h⟩)))
    · exact funext (not_not.mp (fun h => hg (Or.inr h)))

end KacChapterSeven
