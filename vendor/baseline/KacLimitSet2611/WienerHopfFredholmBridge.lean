import KacLimitSet2611.PrincipalMinorExpansion
import KacLimitSet2611.OrderedMinorSum
import KacLimitSet2611.WienerHopfIntegratedMinor
import KacLimitSet2611.WienerHopfFiniteRankDet

/-! The actual kernel Fredholm series equals the limit of the previously constructed
finite-rank operator determinants. The finite-rank identity is proved for every real
parameter; identification with the positive Gram logarithmic limit uses q ≥ 0. -/

open Matrix Finset Filter Topology

namespace KacLimitSet2611

theorem det_one_add_smul_ordered_expansion (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) (q : ℝ) :
    (1+q • A).det = ∑ k ∈ range (N+1), q^k *
      ((∑ p : Fin k → Fin N, (A.submatrix p p).det)/(k.factorial : ℝ)) := by
  classical
  rw [det_one_add_smul_eq_sum_principal_minors]
  symm
  calc
    _ = ∑ k ∈ range (N+1), ∑ s : Finset (Fin N) with s.card = k,
        q^s.card * (A.submatrix (fun i : s => i.val) (fun i : s => i.val)).det := by
      apply sum_congr rfl
      intro k _
      rw [sum_ordered_principal_minors]
      have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      rw [mul_div_cancel_left₀ _ hf, mul_sum]
      apply sum_congr rfl
      intro s hs
      rw [(mem_filter.mp hs).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to (by
      intro s _
      simp only [mem_range]
      have hh := s.card_le_univ
      simp only [Fintype.card_fin] at hh
      omega) _

theorem whSectionFredholmSeries_eq_gramDet (L q : ℝ) (N : ℕ) :
    whSectionFredholmSeries L q N = whGramSectionDet L q N := by
  rw [whSectionFredholmSeries_eq_finite_sum, whGramSectionDet_eq_det,
    det_one_add_smul_ordered_expansion]
  simp_rw [whSectionFredholmCoeff_eq_ordered_gram_minors]

/-- Kernel dominated convergence now proves convergence of the actual finite-rank
determinants for every real q, without an assumed determinant convergence interface. -/
theorem tendsto_whGramSectionDet_to_kernelSeries (L q : ℝ) (hL : 0 ≤ L) :
    Tendsto (whGramSectionDet L q) atTop (𝓝 (whFredholmKernelSeries L q)) := by
  have he : whGramSectionDet L q = whSectionFredholmSeries L q := by
    funext N
    exact (whSectionFredholmSeries_eq_gramDet L q N).symm
  rw [he]
  exact tendsto_whSectionFredholmSeries L q hL

theorem whFredholmKernelSeries_eq_gramDetLimit (L q : ℝ) (hL : 0 ≤ L) (hq : 0 ≤ q) :
    whFredholmKernelSeries L q = whGramDetLimit L q :=
  tendsto_nhds_unique (tendsto_whGramSectionDet_to_kernelSeries L q hL)
    (tendsto_whGramSectionDet L q hq)

theorem whSectionFredholmSeries_eq_compressionDet (L q : ℝ) (N : ℕ) :
    whSectionFredholmSeries L q N = LinearMap.det (1+q • whFeatureCompression L N) := by
  rw [whFeatureCompression_det, whSectionFredholmSeries_eq_gramDet]

theorem tendsto_whFeatureCompression_det_to_kernelSeries (L q : ℝ) (hL : 0 ≤ L) :
    Tendsto (fun N => LinearMap.det (1+q • whFeatureCompression L N)) atTop
      (𝓝 (whFredholmKernelSeries L q)) := by
  simpa only [whFeatureCompression_det] using tendsto_whGramSectionDet_to_kernelSeries L q hL

theorem whFredholmKernelSeries_log_error (L q : ℝ) (hL : 0 ≤ L) (hq : 0 ≤ q) (N : ℕ) :
    |Real.log (whFredholmKernelSeries L q)-Real.log (whGramSectionDet L q N)| ≤
      (q*L/Real.pi)*(Real.tanh L ^ N)^2 := by
  rw [whFredholmKernelSeries_eq_gramDetLimit L q hL hq]
  exact whGramDetLimit_log_error_geometric L q hL hq N

end KacLimitSet2611
