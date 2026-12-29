import KacChapterSeven.GaussianMargin
import KacLimitSet2611.GaussianZeroSeriesBridge
import KacLimitSet2611.GaussianPowerSeries

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def sampled (S : Finset ℕ) (w : ℕ → ℝ) (u : ℝ) := ∑ i ∈ S, w i * sechFeature i u

def features (u v : ℝ) (i : ℕ) := vec₂ (sechFeature i u) (sechFeature i v)

theorem vec₂_decompose (x y : ℝ) :
    vec₂ x y = x • vec₂ 1 0 + y • vec₂ 0 1 := by
  ext i
  fin_cases i <;> simp [vec₂]

theorem weighted_pair (x u v : ℝ) (i : ℕ) :
    x • features u v i =
      (x*sechFeature i u) • vec₂ 1 0 + (x*sechFeature i v) • vec₂ 0 1 := by
  rw [features,vec₂_decompose (sechFeature i u),smul_add,smul_smul,smul_smul]

theorem vectorSum_pair (S : Finset ℕ) (w : ℕ → ℝ) (u v : ℝ) :
    vectorSum (features u v) S w = vec₂ (sampled S w u) (sampled S w v) := by
  unfold vectorSum sampled
  simp_rw [weighted_pair,Finset.sum_add_distrib, ← Finset.sum_smul]
  exact (vec₂_decompose _ _).symm

theorem gaussian_features :
    ∀ᵐ w ∂gaussianCoefficientMeasure, ∀ u : ℝ, HasSum
      (fun i => w i * sechFeature i u) (gaussianRegularProcess u w) := by
  filter_upwards [gaussianRegularProcess_powerSeries_ae,gaussianPowerSeries_absolute_ae] with w hw hs
  intro u
  rw [hw]
  have ht := ((hs _ (Real.abs_tanh_lt_one u)).of_norm.hasSum).mul_left ((Real.cosh u)⁻¹)
  convert ht using 1
  funext i
  unfold sechFeature
  ring

theorem gaussianPair_sum (u h : ℝ) :
    ∀ᵐ w ∂gaussianCoefficientMeasure,
      HasSum (fun i => w i • features u (u+h) i) (gaussianPair u h w) := by
  filter_upwards [gaussian_features] with w hw
  simp_rw [weighted_pair]
  rw [gaussianPair,vec₂_decompose (gaussianRegularProcess u w)]
  exact ((hw u).smul_const (vec₂ 1 0)).add ((hw (u+h)).smul_const (vec₂ 0 1))

theorem sech_energy (u : ℝ) (S : Finset ℕ) :
    ∑ i ∈ S, sechFeature i u ^ 2 ≤ 1 := by
  have h := hasSum_sechFeature u u
  simp only [sub_self,Real.cosh_zero,inv_one,← sq] at h
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)

theorem features_energy (u v : ℝ) (S : Finset ℕ) :
    ∑ i ∈ S, ‖features u v i‖ ^ 2 ≤ 2 := by
  simp_rw [features,vec₂_sq,Finset.sum_add_distrib]
  linarith only [sech_energy u S,sech_energy v S]

end KacChapterSeven
