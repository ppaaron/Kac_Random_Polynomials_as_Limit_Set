import KacChapterSeven.PaddingHorizon
import KacLimitSet2611.KacBilateralCoupling

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

abbrev BackSample := (Path × Path) × Path
def backPath (p : BackSample) := p.1.1
def backGaussian (p : BackSample) : BiPath :=
  (iidCoefficientSplitEquiv Equiv.intEquivNatSumNat.symm).symm (p.1.2,p.2)

theorem backGaussian_forward (p : BackSample) :
    gaussianForwardCoefficients (backGaussian p) = p.1.2 := by
  let e := iidCoefficientSplitEquiv Equiv.intEquivNatSumNat.symm
  funext j
  exact congrArg (fun x : Path × Path => x.1 j) (e.apply_symm_apply (p.1.2,p.2))

theorem backSample_laws {ν : Measure ℝ} {Q : Measure (Path × Path)} (h : CoupledToGaussian ν Q) :
    MeasurePreserving backPath (Q.prod gaussianCoefficientMeasure) (iidCoefficientMeasure ν) ∧
    MeasurePreserving backGaussian (Q.prod gaussianCoefficientMeasure) gaussianBilateralMeasure := by
  letI := h.1
  let e := iidCoefficientSplitEquiv Equiv.intEquivNatSumNat.symm
  have hx : MeasurePreserving Prod.fst Q (iidCoefficientMeasure ν) := ⟨measurable_fst,h.2.1⟩
  have hg : MeasurePreserving Prod.snd Q gaussianCoefficientMeasure := ⟨measurable_snd,h.2.2⟩
  have hS : MeasurePreserving e gaussianBilateralMeasure
      (gaussianCoefficientMeasure.prod gaussianCoefficientMeasure) := by
    simpa only [iidCoefficientMeasure_gaussian] using
      measurePreserving_iidCoefficientSplit Equiv.intEquivNatSumNat.symm (gaussianReal 0 1)
  exact ⟨hx.comp measurePreserving_fst,(MeasurePreserving.symm e hS).comp
    (hg.prod (MeasurePreserving.id gaussianCoefficientMeasure))⟩

def padU (K : ℕ) := 2*padScale K ^ (5*basePower 1)
def padE (K : ℕ) := (padScale K ^ 4)⁻¹
def backgroundClose (K : ℕ) (x : Path) (g : BiPath) :=
  SignedIntervals (2*K) (padU K) (2*padE K) x (gaussianForwardCoefficients g)

theorem padded_control :
    ∀ᶠ K in atTop, ∀ p : BackSample, p.1 ∉ signedMiss (padIndex K)
        (2*logHorizon (padIndex K) ^ basePower 1) (2*((logHorizon (padIndex K)^1)⁻¹)) →
      backgroundClose K (backPath p) (backGaussian p) := by
  filter_upwards [pad_horizon] with K hK p hp
  unfold backgroundClose
  rw [backGaussian_forward]
  have ht := horizon_pos (padIndex K)
  have hA : 0 < padScale K := Real.exp_pos _
  intro σ hσ i j hij hj
  apply ((not_not.mp hp) σ hσ i j hij (hj.trans hK.1)).trans
  unfold padU padE
  rw [pow_one,pow_mul]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hK.2.2 _) (by norm_num)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) hK.2.1) (by norm_num)) (by positivity)

end KacChapterSeven
