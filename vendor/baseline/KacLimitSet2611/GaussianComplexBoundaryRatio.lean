import KacLimitSet2611.ComplexGridFactorization
import KacLimitSet2611.ComplexGridScalarBound
import KacLimitSet2611.ComplexEndpointBound
import KacLimitSet2611.ComplexGeneratingParameter

/-! The normalized squared generating function is differentiable on a
half plane and is polynomially bounded on bounded subsets, uniformly
in the window length. -/
open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped Matrix Topology

namespace KacLimitSet2611

noncomputable def gaussianComplexBoundaryRatio (L : ℝ) (q : ℂ) : ℂ :=
  (countPgf gaussianCoefficientMeasure (gaussianIntervalZeroCount 0 L)
    (complexGeneratingParameter q))^2 / complexWhFredholmKernelSeries L q

theorem differentiableOn_gaussianComplexBoundaryRatio {L : ℝ} (hL : 0 < L) :
    DifferentiableOn ℂ (gaussianComplexBoundaryRatio L) {q | -(1/4:ℝ)<q.re} := by
  have hP := (gaussianZeroCount_pgf_entire L).differentiableOn
  have hZ := differentiableOn_complexGeneratingParameter.mono (fun q hq => by
    change -(1/4:ℝ) < q.re at hq
    change -1 < q.re
    linarith)
  have hA := (hP.comp hZ (mapsTo_univ _ _)).pow 2
  have hD := (complexWhFredholmKernelSeries_entire hL.le).differentiableOn.mono
    (subset_univ {q : ℂ | -(1/4:ℝ)<q.re})
  exact hA.div hD (fun _ hq => complexWhFredholmKernelSeries_ne_zero hL hq)

theorem gaussianComplexBoundaryRatio_zero (L : ℝ) : gaussianComplexBoundaryRatio L 0 = 1 := by
  rw [gaussianComplexBoundaryRatio,complexGeneratingParameter_zero]
  have h := complexWhFredholmKernelSeries_ofReal L 0
  rw [Complex.ofReal_zero,whFredholmKernelSeries_zero_tilt,Complex.ofReal_one] at h
  simp [h,countPgf]

theorem gaussianComplexBoundaryRatio_ofReal (L : ℝ) {q : ℝ} (hq : -1 < q) :
    gaussianComplexBoundaryRatio L (q:ℂ) =
      (((mgf (gaussianZeroCount L) gaussianCoefficientMeasure (Real.log (1+q)/2))^2 /
        whFredholmKernelSeries L q : ℝ):ℂ) := by
  rw [gaussianComplexBoundaryRatio,complexGeneratingParameter_ofReal hq,countPgf_exp_eq_mgf,
    complexWhFredholmKernelSeries_ofReal,Complex.ofReal_div,Complex.ofReal_pow]
  rfl

theorem norm_gaussianComplexBoundaryRatio_le {L : ℝ} (hL : 0 < L) (M : ℝ) (hM : 0 ≤ M)
    {q : ℂ} (hq : -(1/4:ℝ) < q.re) (hqm : ‖q‖ ≤ M) :
    ‖gaussianComplexBoundaryRatio L q‖ ≤ complexEndpointConstant (2+M)*(1+L)^4 := by
  let z := complexGeneratingParameter q
  let p := (1-z)/2
  let P := 2+M
  let C := complexEndpointConstant P*(1+L)^4
  have hz : z^2-1 = q := by
    have h := complexGeneratingParameter_sq (show -1 < q.re by linarith)
    change z^2 = _ at h
    rw [h]
    ring
  have hp : ‖p‖ ≤ P := by
    have hz' := norm_complexGeneratingParameter_le (show -1 < q.re by linarith) hM hqm
    change ‖z‖ ≤ 1+M at hz'
    dsimp only [p,P]
    rw [norm_div]
    have h2 : ‖(2:ℂ)‖ = 2 := by norm_num
    rw [h2]
    have t := norm_sub_le (1:ℂ) z
    rw [norm_one] at t
    linarith
  have hmag : ∀ᶠ m in atTop,
      ‖(countPgf gaussianCoefficientMeasure (gaussianGridSignCount 0 L m) z)^2‖ ≤
        ‖complexGridScalarDet L m q‖*C := by
    filter_upwards [eventually_gaussianGrid_complex_spectral_gap hL M] with m hm
    let x := gaussianUniformNodes L m
    let T := gaussianDiscreteWienerHopfMatrix x
    let H := gaussianDiscreteWienerHopfMatrix_uniform_hermitian L m
    let R := 1+q • T.map Complex.ofReal
    let S := cellSignMatrix (m+1)
    let g := gaussianGridEndpointIncrement x (x 0)
    let h := gaussianGridEndpointIncrement x (x (Fin.last (m+1)))
    let δ := gaussianGridStep 0 L m
    have hδ := (gaussianGridStep_pos hL m).le
    have hlen : δ*(Fintype.card (Fin (m+1)):ℝ) = L := by
      simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
      exact gaussianGridStep_mul_cells L m
    have hunit : IsUnit (complexGridScalarDet L m q) := by
      apply isUnit_iff_ne_zero.mpr
      change R.det ≠ 0
      rw [det_complex_real_matrix_one_add T H]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ =>
        norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le (hm q hq hqm i)))
    have hR (a b : Fin (m+1) → ℝ) :
        ‖(fun i => (a i:ℂ)) ⬝ᵥ R⁻¹ *ᵥ (fun i => (b i:ℂ))‖ ≤
          2*(euclideanVectorNorm a*euclideanVectorNorm b) := by
      have he := norm_complex_real_matrix_inv_bilinear_le T H q a b
        (by norm_num : (0:ℝ)<1/2) (hm q hq hqm)
      norm_num at he
      exact he
    have hxm : Monotone x := fun i j hij => gaussianGridPoint_mono hL.le m (Fin.le_def.mp hij)
    have hinc (y : ℝ) (i : Fin (m+1)) : |gaussianGridEndpointIncrement x y i| ≤ δ := by
      obtain ⟨hlo,hhi⟩ := gaussianGridEndpointIncrement_bounds x hxm y i
      rw [abs_of_nonneg hlo]
      have he := gaussianUniformNodes_succ_sub L m i
      change x i.succ-x i.castSucc = δ at he
      rw [he] at hhi
      have hp' : 2/Real.pi ≤ 1 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
      exact hhi.trans ((mul_le_mul_of_nonneg_right hp' hδ).trans_eq (one_mul _))
    have hS (i j : Fin (m+1)) : |S i j| ≤ 1 := by
      change |cellSignMatrix _ i j| ≤ _
      rw [cellSignMatrix_apply]
      rcases lt_trichotomy i j with hl | he | hr
      · norm_num [hl,hl.asymm]
      · subst j
        norm_num
      · norm_num [hr,hr.asymm]
    have hf := gaussianGrid_countPgf_sq_factor_complex hL m z (hz.symm ▸ hunit)
    dsimp only at hf
    rw [hz] at hf
    rw [hf,norm_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_complexEndpointCorrection_det_le p P L δ hp hδ hlen R S g h
        (hinc (x 0)) (hinc (x (Fin.last _))) hS hR) (norm_nonneg _)
  have hn := ((tendsto_gaussianGrid_countPgf hL z).pow 2).norm
  have hd := ((tendsto_complexGridScalarDet hL q).norm).mul_const C
  have h := le_of_tendsto_of_tendsto hn hd hmag
  rw [gaussianComplexBoundaryRatio,norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr (complexWhFredholmKernelSeries_ne_zero hL hq))).mpr
  change _ ≤ C*‖complexWhFredholmKernelSeries L q‖
  rw [mul_comm C]
  exact h

end KacLimitSet2611
