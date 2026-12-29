import KacChapterSeven.RowSafety

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem row_safe_typical {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (G : ℕ → Ω → Path) (hG : ∀ n, MeasurePreserving (G n) μ gaussianCoefficientMeasure)
    {β κ : ℝ} (hβ₁ : β < 1) (hκ : (3:ℝ)/4 < κ) :
    ∃ B > (0:ℝ), ∀ ε > (0:ℝ), ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, G n ω ∈ rowSafe B β κ ε n := by
  let M := kacMainPartitionCount β
  let x := kacMainPartitionPoint β
  let a (n : ℕ) (j : Fin (M n)) := x n j.val
  let b (n : ℕ) (j : Fin (M n)) := x n (j.val+1)
  have hMs : ∀ᶠ n : ℕ in atTop, M n ≤ n+1 :=
    (eventually_kacMainPartition_spec hβ₁).mono (fun _ h => h.2.1)
  have hgeom := eventually_kacMainPartition_geometry hβ₁
  have hcountG := ae_gaussian_row_shortCell_zeroCounts_lt_threshold G hG M hMs a b
    (show (0:ℝ)<1/8 by norm_num) (by norm_num)
    (hgeom.mono (fun n hn (j : Fin (M n)) =>
      ⟨by change x n j.val ≤ x n (j.val+1); linarith only [(hn j).2.2.1],
        (hn j).2.2.2⟩))
  obtain ⟨B,hB,hD⟩ := exists_ae_gaussian_row_unit_derivative_bound G hG M a hMs
  have hbad := ae_all_iff.mpr (fun p : ℕ => ae_gaussian_mainPartition_badCount_le G hG hB hβ₁ hκ
    (show 0 < 1/((p:ℝ)+1) by positivity))
  refine ⟨B,hB,?_⟩
  intro ε he
  filter_upwards [hcountG,hD,hbad] with ω hcap hd hbad'
  have hv := rowExpense_limit (G := fun n => G n ω) hbad'
  filter_upwards [hv.eventually (ge_mem_nhds he),eventually_gt_atTop 1, hcap,hd]
    with n hn ht h₁ h₂
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast ht)
  refine ⟨(div_le_iff₀ hl).mp hn,mem_iInter.mpr (fun j => ⟨h₁ j,?_⟩)⟩
  rintro ⟨t,hj,h|h⟩
  · exact (h₂ j t hj).1.not_gt h
  · exact (h₂ j t hj).2.not_gt h

end KacChapterSeven
