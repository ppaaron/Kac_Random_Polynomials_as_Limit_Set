import KacChapterSeven.AlmostUniform
import KacLimitSet2611.KacMainWindowScales

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def shortStart (n : ℕ) := kacMainWindowStart 0.95 n
def shortError (n : ℕ) := kacMainTolerance 0.8 n / 2

def profileGuard (n : ℕ) (ε : ℝ) (g : Path) :=
  ∀ b ∈ Icc (shortStart n) (gaussianFiniteCoreEndpoint n), ∀ u : Path, kacPolynomial u n ≠ 0 →
    (∀ t ∈ Icc (shortStart n) b, JetClose (kacSechEval g n) (kacSechEval u n) t (shortError n/2)) →
    (gaussianIntervalZeroCount (shortStart n) b g:ℝ) ≤
      (realRootCount (kacPolynomial u n) (Icc (Real.tanh (shortStart n)) (Real.tanh b)):ℝ) +
        ε*Real.log n

theorem poly_jet_small :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)⁻¹ ≤ shortError n/2 := by
  have ht := tendsto_kacMainWindowStart_div_log (by norm_num : (0.8:ℝ) < 1)
  filter_upwards [ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    tendsto_log_natCast_atTop.eventually (eventually_ge_atTop (2*Real.log 2)),
    eventually_gt_atTop 1] with n h hlog hn
  have hp : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  rw [div_le_iff₀ hp] at h
  have hh : -Real.log ((n:ℝ)+1) ≤ -kacMainWindowStart 0.8 n - Real.log 2 := by
    have hu := Real.log_le_log (show 0 < (n:ℝ) by positivity) (show (n:ℝ) ≤ n+1 by linarith)
    linarith only [h,hu,hlog]
  have hv := Real.exp_le_exp.mpr hh
  rw [Real.exp_neg,Real.exp_log (by positivity),Real.exp_sub,Real.exp_log (by norm_num)] at hv
  unfold shortError kacMainTolerance
  linarith only [hv]

theorem series_typical {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (G : ℕ → Ω → Path) (hG : ∀ n, MeasurePreserving (G n) μ gaussianCoefficientMeasure) :
    Typical μ (fun n ω => SeriesGood n (G n ω)) := by
  have he : Typical μ (fun n ω => G n ω ∉ gaussianFiniteCoefficientEnvelopeBad n) := by
    apply Typical.of_meas (fun n =>
      ((hG n).measurable (measurableSet_gaussianFiniteCoefficientEnvelopeBad _)).compl)
    apply ae_eventually_notMem_of_summable_measureReal
      (E := fun n => G n ⁻¹' gaussianFiniteCoefficientEnvelopeBad n)
    exact summable_gaussianFiniteCoefficientEnvelopeBad.congr (fun n =>
      ((hG n).measureReal_preimage (measurableSet_gaussianFiniteCoefficientEnvelopeBad
        n).nullMeasurableSet).symm)
  have hs : Typical μ (fun n ω =>
      (fun t => gaussianRegularProcess t (G n ω)) = kacSechPowerSeries (G n ω)) := by
    apply Typical.of_ae
    exact ae_all_iff.mpr (fun n => ((hG n).quasiMeasurePreserving.ae
      gaussianRegularProcess_powerSeries_ae).mono (fun _ h => funext h))
  exact (he.combine hs).push (Eventually.of_forall (fun _ _ h =>
    ⟨fun j => le_of_not_gt (fun hh => h.1 ⟨j,hh⟩),h.2⟩))

end KacChapterSeven
