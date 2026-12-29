import KacChapterSeven.CoreGood

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def finitePath (n : ℕ) (x : Path) : Path := fun j => if j ≤ n then x j else 0

theorem finitePath_agree {n m : ℕ} (hx : Path) (hm : m ≤ n) :
    kacSechEval (finitePath n hx) m = kacSechEval hx m := by
  funext t
  unfold kacSechEval kacEval
  congr 1
  exact Finset.sum_congr rfl (fun i hi => by
    have h : i ≤ n := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hm
    simp only [finitePath,if_pos h])

theorem finitePath_series (n : ℕ) (x : Path) :
    kacSechPowerSeries (finitePath n x) = kacSechEval x n := by
  rw [←finitePath_agree x (le_refl n)]
  funext t
  unfold kacSechPowerSeries gaussianPowerSeries kacSechEval kacEval
  congr 1
  apply tsum_eq_sum
  intro i hi
  have hn : ¬ i ≤ n := fun h => hi (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  simp [finitePath,hn]

theorem finite_jet_compare :
    ∀ᶠ m in atTop, ∀ (n : ℕ), m ≤ n → ∀ (x g : Path), SeriesGood m g →
      (∀ i ≤ n, |x i| ≤ (m:ℝ)+1) →
      ∀ t : ℝ, |t| ≤ gaussianFiniteCoreEndpoint m → ∀ d : ℝ,
        JetClose (kacSechEval x m) (kacSechEval g m) t d →
        JetClose (fun r => gaussianRegularProcess r g) (kacSechEval x n) t
          (((m:ℝ)+1)⁻¹ + d + ((m:ℝ)+1)⁻¹) := by
  filter_upwards [eventually_kacSechCore_value_deriv_truncation_le 1 0]
    with m h n hm x g hg hx t ht d hc
  simp only [add_zero,pow_one] at h
  have hv (i : ℕ) : |finitePath n x i| ≤ ((m:ℝ)+1)*((i:ℝ)+1) := by
    unfold finitePath
    split_ifs with hi
    · exact (hx _ hi).trans (le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    · rw [abs_zero]; positivity
  have h₁ : JetClose (kacSechPowerSeries (finitePath n x))
      (kacSechEval (finitePath n x) m) t ((m:ℝ)+1)⁻¹ := h _ hv _ ht
  rw [finitePath_series,finitePath_agree x hm] at h₁
  have h₂ : JetClose (kacSechPowerSeries g) (kacSechEval g m) t ((m:ℝ)+1)⁻¹ :=
    h _ hg.1 _ ht
  rw [hg.2]
  exact (h₂.trans hc.symm).trans h₁.symm

end KacChapterSeven
