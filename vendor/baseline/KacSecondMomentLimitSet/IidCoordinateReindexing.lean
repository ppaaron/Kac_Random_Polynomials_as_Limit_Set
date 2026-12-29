import KacSecondMomentLimitSet.FiniteLagBandVector
import KacLimitSet2611.IidTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory KacLimitSet2611

namespace KacSecondMomentLimitSet

theorem iid_injective_path_reindex_preserving {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (f : ℕ → ℕ) (hf : Function.Injective f) :
    MeasurePreserving (fun ξ : ℕ → ℝ => fun i => ξ (f i)) (iidCoefficientMeasure ν) (iidCoefficientMeasure ν) := by
  apply measurePreserving_iidCoefficientPaths
  · intro i
    exact measurable_pi_apply _
  · exact (iidCoefficient_independent ν).precomp hf
  · intro i
    exact (iidCoefficient_hasLaw ν (f i)).map_eq

theorem iid_injective_coordinate_vector_law {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {ι : Type*} [Countable ι] (f g : ι → ℕ) (hf : Function.Injective f) (hg : Function.Injective g) :
    (iidCoefficientMeasure ν).map (fun ξ : ℕ → ℝ => fun i => ξ (f i)) =
      (iidCoefficientMeasure ν).map (fun ξ : ℕ → ℝ => fun i => ξ (g i)) := by
  have hIdent (j : ℕ) : IdentDistrib (fun ξ : ℕ → ℝ => ξ j) (fun ξ : ℕ → ℝ => ξ 0)
      (iidCoefficientMeasure ν) (iidCoefficientMeasure ν) :=
    ⟨(measurable_pi_apply j).aemeasurable,(measurable_pi_apply 0).aemeasurable,
      (iidCoefficient_hasLaw ν j).map_eq.trans (iidCoefficient_hasLaw ν 0).map_eq.symm⟩
  exact (identDistrib_iid_reindex (iidCoefficient_independent ν) hIdent hf hg).map_eq

theorem reversed_lag_band_vector_law {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (n m N : ℕ) (hEnd : m+N ≤ n) :
    (iidCoefficientMeasure ν).map (fun ξ : ℕ → ℝ => fun j : Fin (N+1) => ξ (n-(m+j.val))) =
      lagBandVectorMeasure ν m N := by
  apply iid_injective_coordinate_vector_law (fun j : Fin (N+1) => n-(m+j.val)) (fun j : Fin (N+1) => m+j.val)
  · intro i j h
    change n-(m+i.val) = n-(m+j.val) at h
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  · intro i j h
    change m+i.val = m+j.val at h
    apply Fin.ext
    omega

theorem iid_disjoint_index_vector_families {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {ι : Type*} {κ : ι → Type*} (f : ∀ i, κ i → ℕ)
    (hf : Function.Injective (fun p : (i : ι) × κ i => f p.1 p.2)) :
    iIndepFun (fun i (ξ : ℕ → ℝ) j => ξ (f i j)) (iidCoefficientMeasure ν) :=
  iIndepFun_curry_family (fun i j => measurable_pi_apply _) ((iidCoefficient_independent ν).precomp hf)

end KacSecondMomentLimitSet
