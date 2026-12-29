import KacChapterSeven.LowerPerturbation
import KacChapterSeven.FiniteJet

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def rowExpense (B β κ : ℝ) (n : ℕ) (g : Path) : ℝ :=
  1+(gaussianMainCellRootThreshold n:ℝ)*((gaussianMainPartitionBadCount B β κ n g:ℝ)+1)

def rowSafe (B β κ ε : ℝ) (n : ℕ) : Set Path :=
  {g | rowExpense B β κ n g ≤ ε*Real.log n} ∩
    ⋂ j : Fin (kacMainPartitionCount β n),
      let a := kacMainPartitionPoint β n j.val
      let b := kacMainPartitionPoint β n (j.val+1)
      {g | gaussianIntervalZeroCount a b g < gaussianMainCellRootThreshold n} ∩
        (gaussianUnitDerivativeBad a (B*Real.log ((n:ℝ)+1)))ᶜ

theorem rowSafe_meas (B β κ ε : ℝ) (n : ℕ) : MeasurableSet (rowSafe B β κ ε n) := by
  have hb : Measurable (gaussianMainPartitionBadCount B β κ n) :=
    measurable_finiteCandidateCellCount _ (fun _ =>
      (measurableSet_gaussianEndpointCellBad _ _ _).union
        (measurableSet_gaussianGridJetCellBad _ _ _))
  have hr : Measurable (rowExpense B β κ n) :=
    measurable_const.add (measurable_const.mul
      (((Measurable.of_discrete (f := fun k : ℕ => (k:ℝ))).comp hb).add_const _))
  apply (measurableSet_le hr measurable_const).inter
  apply MeasurableSet.iInter
  intro j
  exact (measurableSet_lt (measurable_gaussianIntervalZeroCount _ _) measurable_const).inter
    (measurableSet_gaussianUnitDerivativeBad _ _).compl

theorem rowExpense_limit {B β κ : ℝ} {G : ℕ → Path}
    (h : ∀ p : ℕ, ∀ᶠ n : ℕ in atTop, gaussianMainPartitionBadCount B β κ n (G n) ≤
      64*kacMainBadCellThreshold (1/((p:ℝ)+1)) n) :
    Tendsto (fun n => rowExpense B β κ n (G n) / Real.log n) atTop (𝓝 0) := by
  let f (n : ℕ) := 1+(gaussianMainCellRootThreshold n:ℝ)*
    (gaussianMainPartitionBadCount B β κ n (G n):ℝ)
  have hu : Tendsto (fun n => f n / Real.log n) atTop (𝓝 0) := by
    apply tendsto_div_log_zero_of_main_count_bounds
    intro p
    filter_upwards [h p] with n hn
    have ht : (gaussianMainPartitionBadCount B β κ n (G n):ℝ) ≤
        64*(kacMainBadCellThreshold (1/((p:ℝ)+1)) n:ℝ) := by exact_mod_cast hn
    unfold f
    rw [abs_of_nonneg (by positivity)]
    have hv := mul_le_mul_of_nonneg_left ht
      (Nat.cast_nonneg (gaussianMainCellRootThreshold n) : (0:ℝ) ≤ _)
    linarith only [hv,show (0:ℝ) ≤ (gaussianMainCellRootThreshold n:ℝ)*
      (gaussianMainPartitionBadCount B β κ n (G n):ℝ) by positivity]
  have ht := hu.add tendsto_gaussianMainCellRootThreshold_div_log
  rw [add_zero] at ht
  refine ht.congr (fun n => ?_)
  dsimp only [f,rowExpense]
  ring

end KacChapterSeven
