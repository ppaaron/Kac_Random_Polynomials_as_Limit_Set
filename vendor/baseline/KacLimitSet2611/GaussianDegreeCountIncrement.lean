import KacLimitSet2611.GaussianAdjacentDegreeC1
import KacLimitSet2611.GaussianRowsMainComparison
import KacLimitSet2611.GaussianMovingWindow
import KacLimitSet2611.MainWindowDegreeIncrement

/-! Consecutive Gaussian degrees have the same main-window zero count
up to o(log n), including the change in the window endpoints. -/
open Filter MeasureTheory Set
open scoped Topology

namespace KacLimitSet2611

theorem ae_gaussianSignedDegree_count_increment {σ β κ : ℝ}
    (hσ : |σ|=1) (hκ : (3:ℝ)/4<κ) (hκβ : κ<β) (hβ : β<1) :
    ∀ᵐ ω ∂gaussianBilateralMeasure, Tendsto (fun n : ℕ =>
      ((gaussianIntervalZeroCount (kacMainWindowStart β (n+1)) (gaussianFiniteCoreEndpoint (n+1))
        (gaussianSignedDegreeRow σ (n+1) ω):ℝ) -
        (gaussianIntervalZeroCount (kacMainWindowStart β n) (gaussianFiniteCoreEndpoint n)
          (gaussianSignedDegreeRow σ n ω):ℝ))/Real.log (n:ℝ)) atTop (𝓝 0) := by
  let g := gaussianSignedDegreeRow σ
  let h (n : ℕ) := g (n+1)
  have hp (n : ℕ) : MeasurePreserving (g n) gaussianBilateralMeasure gaussianCoefficientMeasure :=
    gaussianSignedDegreeRow_measurePreserving hσ n
  have h₀ : 0<β := by linarith only [hκ,hκβ]
  have hσ₀ : σ≠0 := by intro hz; rw [hz,abs_zero] at hσ; norm_num at hσ
  have hFixed := ae_gaussian_rows_mainWindow_count_comparison_of_C1 g h hp (fun n => hp (n+1))
    hσ₀ hβ hκ (ae_gaussianSignedDegreeRow_succ_C1_close hσ h₀ hκβ)
  have hMove := ae_gaussian_rows_moving_interval_count_comparison h (fun n => hp (n+1))
    (tendsto_abs_kacMainWindowStart_increment h₀.le hβ.le)
    tendsto_abs_gaussianFiniteCoreEndpoint_increment
  filter_upwards [hMove,hFixed] with ω hM hF
  have ht := hM.add hF
  rw [zero_add] at ht
  refine ht.congr (fun n => ?_)
  dsimp only [h,g]
  ring

theorem ae_gaussianDegreeExterior_count_increment {β κ : ℝ}
    (hκ : (3:ℝ)/4<κ) (hκβ : κ<β) (hβ : β<1) :
    ∀ᵐ ω ∂gaussianBilateralMeasure, Tendsto (fun n : ℕ =>
      ((gaussianDegreeExteriorZeroCount (n+1) (kacMainWindowStart β (n+1))
        (gaussianFiniteCoreEndpoint (n+1)) ω:ℝ) -
        (gaussianDegreeExteriorZeroCount n (kacMainWindowStart β n)
          (gaussianFiniteCoreEndpoint n) ω:ℝ))/Real.log (n:ℝ)) atTop (𝓝 0) := by
  have hpos : |(1:ℝ)|=1 := by norm_num
  have hneg : |(-1:ℝ)|=1 := by norm_num
  filter_upwards [ae_gaussianSignedDegree_count_increment hpos hκ hκβ hβ,
    ae_gaussianSignedDegree_count_increment hneg hκ hκβ hβ,
    ae_gaussianSignedDegreeRow_regularProcess hpos,ae_gaussianSignedDegreeRow_regularProcess hneg]
    with ω hposStep hnegStep hp hn
  let a := kacMainWindowStart β
  let b := gaussianFiniteCoreEndpoint
  have hCount (n : ℕ) (ha : 0 < a n) :
      gaussianDegreeExteriorZeroCount n (a n) (b n) ω =
        gaussianIntervalZeroCount (a n) (b n) (gaussianSignedDegreeRow 1 n ω) +
        gaussianIntervalZeroCount (a n) (b n) (gaussianSignedDegreeRow (-1) n ω) := by
    have hp' (t : ℝ) : gaussianRegularProcess t (gaussianSignedDegreeRow 1 n ω) =
        gaussianDegreeProcess (n:ℤ) t ω := by simpa only [one_mul] using hp n t
    have hn' (t : ℝ) : gaussianRegularProcess t (gaussianSignedDegreeRow (-1) n ω) =
        gaussianDegreeProcess (n:ℤ) (-t) ω := by simpa only [neg_one_mul] using hn n t
    have hfinP := gaussianIntervalZeroCount_finite (a n) (b n) (gaussianSignedDegreeRow 1 n ω)
    have hfinN := gaussianIntervalZeroCount_finite (a n) (b n) (gaussianSignedDegreeRow (-1) n ω)
    simp only [hp'] at hfinP
    simp only [hn'] at hfinN
    simpa only [gaussianDegreeExteriorZeroCount,gaussianIntervalZeroCount,hp',hn'] using
      ncard_zeroSet_two_signed_intervals ha hfinP hfinN
  have ha : ∀ᶠ n : ℕ in atTop, 0 < a n :=
    (eventually_kacMainWindowStart_lt_coreEndpoint hβ).mono (fun _ h => h.1)
  have hadd := hposStep.add hnegStep
  rw [zero_add] at hadd
  apply hadd.congr'
  filter_upwards [ha,(tendsto_add_atTop_nat 1).eventually ha] with n hn hn'
  change _ = ((gaussianDegreeExteriorZeroCount (n+1) (a (n+1)) (b (n+1)) ω:ℝ) -
    (gaussianDegreeExteriorZeroCount n (a n) (b n) ω:ℝ))/Real.log (n:ℝ)
  have hsucc := hCount (n+1) hn'
  push_cast at hsucc
  rw [hCount n hn,hsucc,Nat.cast_add,Nat.cast_add]
  ring

end KacLimitSet2611
