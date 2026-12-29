import KacLimitSet2611.KacMainGrid
import KacLimitSet2611.KacMainPartitionGeometry
import KacLimitSet2611.GaussianPartitionBadCells
import KacLimitSet2611.GaussianArrayUnitDerivativeBound

/-! Borel–Cantelli bounds the total number of cells flagged by either
Gaussian test in every sufficiently large degree. -/
open Filter MeasureTheory Set
open scoped Topology

namespace KacLimitSet2611

noncomputable def gaussianMainPartitionBadCount (B β κ : ℝ) (n : ℕ) (ω : ℕ → ℝ) : ℕ :=
  finiteCandidateCellCount (fun i : Fin (kacMainPartitionCount β n) =>
    let x := kacMainPartitionPoint β n
    let δ := kacMainTolerance κ n
    gaussianEndpointCellBad (x i.val) (x (i.val+1)) δ ∪
      gaussianGridJetCellBad (x i.val) (gaussianMainGridSize B κ n) δ) ω

theorem ae_gaussian_mainPartition_badCount_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (g : ℕ → Ω → ℕ → ℝ) (hg : ∀ n, MeasurePreserving (g n) μ gaussianCoefficientMeasure)
    {B β κ ε : ℝ} (hB : 0 < B) (hβ : β < 1) (hκ : (3:ℝ)/4 < κ) (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      gaussianMainPartitionBadCount B β κ n (g n ω) ≤ 64*kacMainBadCellThreshold ε n := by
  let E (n : ℕ) (_ : Fin 1) := gaussianPartitionBadCellExcess (kacMainPartitionCount β n)
    (kacMainPartitionPoint β n) (gaussianMainGridSize B κ n) (kacMainBadCellThreshold ε n)
    (kacMainTolerance κ n)
  let C := 80*(2*B+3)
  have hC : 0 < C := by unfold C; positivity
  have htail : ∀ᶠ n : ℕ in atTop, ∀ j, gaussianCoefficientMeasure.real (E n j) ≤
      64*((((n:ℝ)+1)^3)⁻¹) := by
    filter_upwards [eventually_kacMainPartition_spec hβ,
      eventually_main_badCellTail_le hκ hε hC one_le_gaussianBadCellCovarianceFactor,
      eventually_kacMainTolerance_le_one (by linarith only [hκ]),
      tendsto_log_natCast_atTop.eventually (eventually_ge_atTop (1:ℝ)),
      eventually_ge_atTop (2:ℕ)] with n hn htail hδ hT hn₂ j
    obtain ⟨_,_,hM,_,_,_,hstep⟩ := hn
    let M := kacMainPartitionCount β n
    let T := Real.log (n:ℝ)
    let δ := kacMainTolerance κ n
    let m := gaussianMainGridSize B κ n
    let R := C*T^2*δ
    have hd : 0 < δ := kacMainTolerance_pos _ _
    have hT₀ : 0 ≤ T := Real.log_natCast_nonneg n
    have hR : 0 ≤ R := mul_nonneg (mul_nonneg hC.le (sq_nonneg _)) hd.le
    have hm : (m:ℝ)+2 ≤ (2*B+3)*T/δ := gaussianMainGrid_size_le hB.le hn₂ hT hδ
    have hV : ((M:ℝ)*2)*(2*δ) ≤ R := by
      have hh : (M:ℝ) ≤ 5*T := hM
      have hc : 20≤C := by unfold C; linarith only [hB]
      have hTs : T ≤ T^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hT) hT₀]
      calc
        _ ≤ (20*T)*δ := by
          have hmδ := mul_le_mul_of_nonneg_right hh hd.le
          nlinarith only [hmδ]
        _ ≤ (20*T^2)*δ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hTs (by norm_num)) hd.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) hd.le
    have hJ : ((M:ℝ)*((m:ℝ)+2))*(4*δ)^2 ≤ R := by
      calc
        _ ≤ (5*T*((2*B+3)*T/δ))*(4*δ)^2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact mul_le_mul hM hm (by positivity) (by positivity)
        _ = _ := by unfold R C; field_simp [hd.ne']; ring
    exact (gaussianPartitionBadCellExcess_measureReal_le
      (fun i => ⟨(hstep i).1,(hstep i).2.trans (by norm_num)⟩)
      hd.le hR hV hJ).trans (mul_le_mul_of_nonneg_left htail (by norm_num))
  filter_upwards [ae_gaussian_rows_avoid_small_cells g hg (fun _ => 1)
    (Eventually.of_forall fun n => Nat.succ_le_succ (Nat.zero_le n)) E
    (fun n j => measurableSet_gaussianPartitionBadCellExcess _ _ _ _ _)
    (by norm_num : (0:ℝ) ≤ 64) htail] with ω hω
  filter_upwards [hω] with n hn
  exact gaussianPartitionBadCellCount_le_of_notMem_excess (hn 0)

end KacLimitSet2611
