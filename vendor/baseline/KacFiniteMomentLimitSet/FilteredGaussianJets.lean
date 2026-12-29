import KacFiniteMomentLimitSet.FilteredGaussianPathGeometry

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611

namespace KacFiniteMomentLimitSet

noncomputable def filteredGaussianJetWeight (P : ℝ[X]) (t : ℝ ⊕ ℝ) (n : ℕ) : ℝ :=
  t.elim (fun u => filteredGaussianWeight P u n) (fun u => filteredGaussianDerivativeWeight P u n)

noncomputable def filteredGaussianJetL2 (P : ℝ[X]) (t : ℝ ⊕ ℝ) : Lp ℝ 2 gaussianCoefficientMeasure :=
  t.elim (filteredGaussianProcessL2 P) (filteredGaussianDerivativeL2 P)

noncomputable def filteredGaussianJet (P : ℝ[X]) (t : ℝ ⊕ ℝ) : (ℕ → ℝ) → ℝ :=
  t.elim (filteredGaussianProcess P) (filteredGaussianProcessDeriv P)

theorem filteredGaussianJetL2_eq_series (P : ℝ[X]) (t : ℝ ⊕ ℝ) :
    filteredGaussianJetL2 P t = gaussianWeightedSeriesL2 (filteredGaussianJetWeight P t) := by
  rcases t with u | u
  · rfl
  · exact filteredGaussianDerivativeL2_eq_series P u

theorem filteredGaussianJetWeight_absolute_summable (P : ℝ[X]) (t : ℝ ⊕ ℝ) :
    Summable (fun n => |filteredGaussianJetWeight P t n|) := by
  rcases t with u | u
  · exact filteredGaussianWeight_absolute_summable P u
  · exact filteredGaussianDerivativeWeight_absolute_summable P u

theorem filteredGaussianJetL2_ae {P : ℝ[X]} (hP : P ≠ 0) {t : ℝ ⊕ ℝ} (ht : 2 ≤ t.elim id id) :
    filteredGaussianJetL2 P t =ᵐ[gaussianCoefficientMeasure] filteredGaussianJet P t := by
  rcases t with u | u
  · exact (filteredGaussianProcess_ae_eq_L2 P u).symm
  · exact (filteredGaussianProcessDeriv_ae_eq_L2 hP ht).symm

theorem filteredGaussianJet_finiteJoint {ι : Type*} [Fintype ι] (P : ι → ℝ[X]) (t : ι → ℝ ⊕ ℝ)
    (hP : ∀ i, P i ≠ 0) (ht : ∀ i, 2 ≤ (t i).elim id id) :
    HasGaussianLaw (fun ω i => filteredGaussianJet (P i) (t i) ω) gaussianCoefficientMeasure := by
  have hAE (i : ι) : gaussianWeightedSeriesL2 (filteredGaussianJetWeight (P i) (t i)) =ᵐ[gaussianCoefficientMeasure]
      filteredGaussianJet (P i) (t i) := by
    rw [← filteredGaussianJetL2_eq_series]
    exact filteredGaussianJetL2_ae (hP i) (ht i)
  apply (gaussianWeightedSeriesL2_finiteJoint (fun i => filteredGaussianJetWeight (P i) (t i))
    (fun i => filteredGaussianJetWeight_absolute_summable (P i) (t i))).congr
  filter_upwards [ae_all_iff.mpr hAE] with ω hω
  exact funext hω

theorem filteredGaussianProcess_value_derivative_joint {P : ℝ[X]} (hP : P ≠ 0) {u v : ℝ}
    (hu : 2 ≤ u) (hv : 2 ≤ v) :
    HasGaussianLaw (fun ω => (filteredGaussianProcess P u ω, filteredGaussianProcessDeriv P v ω)) gaussianCoefficientMeasure := by
  let t : Bool → ℝ ⊕ ℝ
    | false => Sum.inl u
    | true => Sum.inr v
  let A : (Bool → ℝ) →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool => ℝ) false).prod
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool => ℝ) true)
  have hTimes : ∀ i, 2 ≤ (t i).elim id id := by intro i; cases i; exact hu; exact hv
  exact (filteredGaussianJet_finiteJoint (fun _ : Bool => P) t (fun _ => hP) hTimes).map_of_measurable A A.continuous.measurable

theorem filteredGaussianProcess_value_derivative_independent {P : ℝ[X]} (hP : P ≠ 0) {u : ℝ} (hu : 2 ≤ u) :
    IndepFun (filteredGaussianProcess P u) (filteredGaussianProcessDeriv P u) gaussianCoefficientMeasure := by
  apply (filteredGaussianProcess_value_derivative_joint hP hu hu).indepFun_of_covariance_eq_zero
  rw [covariance_congr_ae_real (filteredGaussianProcess_ae_eq_L2 P u) (filteredGaussianProcessDeriv_ae_eq_L2 hP hu),
    l2_covariance_eq, filteredGaussianProcessL2_mean, zero_mul, sub_zero,
    filteredGaussianProcessL2_derivative_orthogonal hP hu]

end KacFiniteMomentLimitSet
