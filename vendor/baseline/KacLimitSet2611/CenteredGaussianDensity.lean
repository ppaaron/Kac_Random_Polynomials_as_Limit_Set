import KacLimitSet2611.MatrixGaussianDensity

/-! The density in inverse covariance form, with a trace bound suitable for domination. -/

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped BigOperators ENNReal MatrixOrder Topology

namespace KacLimitSet2611

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def centeredGaussianPDF (C : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  (Real.sqrt C.det)⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹)^Fintype.card ι *
    Real.exp (-(x ⬝ᵥ (C⁻¹ *ᵥ x))/2)

private theorem transpose_sqrt_eq {C : Matrix ι ι ℝ} : (CFC.sqrt C)ᵀ = CFC.sqrt C := by
  have h : (CFC.sqrt C).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq

theorem sum_sq_inv_sqrt_mulVec_eq {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (x : ι → ℝ) :
    (∑ i, ((CFC.sqrt C)⁻¹ *ᵥ x) i ^ 2) = x ⬝ᵥ (C⁻¹ *ᵥ x) := by
  let A := CFC.sqrt C
  change (∑ i, (A⁻¹ *ᵥ x) i ^ 2) = _
  have hA : A * A = C := CFC.sqrt_mul_sqrt_self C hC.nonneg
  have hAT : Aᵀ = A := transpose_sqrt_eq
  calc
    _ = (A⁻¹ *ᵥ x) ⬝ᵥ (A⁻¹ *ᵥ x) := by simp only [dotProduct, pow_two]
    _ = x ⬝ᵥ (C⁻¹ *ᵥ x) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_nonsing_inv, hAT,
        mulVec_mulVec, ← Matrix.mul_inv_rev, hA, dotProduct_comm]

theorem multivariateGaussian_zero_map_eq_centeredGaussianPDF {C : Matrix ι ι ℝ}
    (hC : C.PosDef) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) C).map WithLp.ofLp =
      (volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (centeredGaussianPDF C x)) := by
  rw [multivariateGaussian_zero_map_ofLp_eq_withDensity hC.posSemidef hC.det_pos.ne']
  congr 1
  funext x
  have hp (t : ℝ) : gaussianPDFReal 0 1 t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t^2/2) := by
    norm_num [gaussianPDFReal]
  simp_rw [hp, Matrix.toLin'_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, centeredGaussianPDF]
  have he : (∑ i, -((CFC.sqrt C)⁻¹ *ᵥ x) i ^ 2 / 2) =
      -(x ⬝ᵥ (C⁻¹ *ᵥ x))/2 := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib, sum_sq_inv_sqrt_mulVec_eq hC.posSemidef]
  simp only [he, mul_assoc, Finset.card_univ]

theorem continuous_centeredGaussianPDF (C : Matrix ι ι ℝ) : Continuous (centeredGaussianPDF C) := by
  have hq : Continuous (fun x : ι → ℝ => x ⬝ᵥ (C⁻¹ *ᵥ x)) := by
    simp only [dotProduct, Matrix.mulVec]
    exact continuous_finset_sum _ (fun i _ => (continuous_apply i).mul
      (continuous_finset_sum _ (fun j _ => continuous_const.mul (continuous_apply j))))
  exact continuous_const.mul (Real.continuous_exp.comp (hq.neg.div_const 2))

theorem continuousAt_centeredGaussianPDF (C : Matrix ι ι ℝ) (x : ι → ℝ) (hC : 0 < C.det) :
    ContinuousAt (fun p : Matrix ι ι ℝ × (ι → ℝ) => centeredGaussianPDF p.1 p.2) (C,x) := by
  have hInv : ContinuousAt (fun p : Matrix ι ι ℝ × (ι → ℝ) => p.1⁻¹) (C,x) := by
    have hi : ContinuousAt (Ring.inverse : ℝ → ℝ) C.det := by
      rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ hC.ne'
    exact (continuousAt_matrix_inv C hi).comp continuous_fst.continuousAt
  have hD : ContinuousAt
      (fun p : Matrix ι ι ℝ × (ι → ℝ) => (Real.sqrt p.1.det)⁻¹) (C,x) :=
    ((Real.continuous_sqrt.comp continuous_fst.matrix_det).continuousAt).inv₀
      (Real.sqrt_pos.2 hC).ne'
  have hx (i : ι) : ContinuousAt (fun p : Matrix ι ι ℝ × (ι → ℝ) => p.2 i) (C,x) :=
    (continuous_apply i).continuousAt.comp continuous_snd.continuousAt
  have hInv' (i j : ι) :
      ContinuousAt (fun p : Matrix ι ι ℝ × (ι → ℝ) => p.1⁻¹ i j) (C,x) := by
    have hc : Continuous (fun M : Matrix ι ι ℝ => M i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact hc.continuousAt.comp hInv
  have hq : ContinuousAt (fun p : Matrix ι ι ℝ × (ι → ℝ) =>
      p.2 ⬝ᵥ (p.1⁻¹ *ᵥ p.2)) (C,x) := by
    simp only [dotProduct, Matrix.mulVec]
    exact tendsto_finset_sum _ (fun i _ => (hx i).mul
      (tendsto_finset_sum _ (fun j _ => (hInv' i j).mul (hx j))))
  exact (hD.mul continuousAt_const).mul
    (Real.continuous_exp.continuousAt.comp (hq.neg.div_const 2))

set_option maxHeartbeats 1000000 in
theorem tendsto_centeredGaussianPDF {α : Type*} {l : Filter α}
    {C₀ : Matrix ι ι ℝ} {x₀ : ι → ℝ} (hd : 0 < C₀.det)
    {C : α → Matrix ι ι ℝ} {x : α → ι → ℝ}
    (hC : Tendsto C l (𝓝 C₀)) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun t => centeredGaussianPDF (C t) (x t)) l (𝓝 (centeredGaussianPDF C₀ x₀)) := by
  let f : Matrix ι ι ℝ × (ι → ℝ) → ℝ := fun p => centeredGaussianPDF p.1 p.2
  let g : α → Matrix ι ι ℝ × (ι → ℝ) := fun t => (C t, x t)
  have hpair : Tendsto g l (𝓝 (C₀,x₀)) := hC.prodMk_nhds hx
  have hf : Tendsto f (𝓝 (C₀,x₀)) (𝓝 (f (C₀,x₀))) :=
    continuousAt_centeredGaussianPDF C₀ x₀ hd
  change Tendsto (f ∘ g) l (𝓝 (f (C₀,x₀)))
  exact hf.comp hpair

theorem sum_sq_le_trace_mul_inverse_quadratic {C : Matrix ι ι ℝ}
    (hC : C.PosDef) (x : ι → ℝ) :
    (∑ i, x i ^ 2) ≤ C.trace * (x ⬝ᵥ (C⁻¹ *ᵥ x)) := by
  let A := CFC.sqrt C
  let w := A⁻¹ *ᵥ x
  have hA : A * A = C := CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg
  have hAT : Aᵀ = A := transpose_sqrt_eq
  have hd : IsUnit A.det := isUnit_iff_ne_zero.mpr (by
    intro hz
    apply hC.det_pos.ne'
    rw [← hA, Matrix.det_mul, hz, zero_mul])
  have hx : A *ᵥ w = x := by
    change A *ᵥ (A⁻¹ *ᵥ x) = x
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, one_mulVec]
  have hrow (i : ι) : (∑ j, A i j ^ 2) = C i i := by
    calc
      _ = (A*Aᵀ) i i := by simp only [Matrix.mul_apply, Matrix.transpose_apply, pow_two]
      _ = _ := by rw [hAT, hA]
  calc
    _ ≤ ∑ i, C i i * (∑ j, w j ^ 2) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [← hrow i, ← hx]
      simpa only [Matrix.mulVec, dotProduct] using
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) w)
    _ = _ := by
      rw [← Finset.sum_mul, sum_sq_inv_sqrt_mulVec_eq hC.posSemidef, Matrix.trace]
      rfl

theorem centeredGaussianPDF_le_of_det_trace {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {d B : ℝ} (hd : 0 < d) (hdet : d ≤ C.det) (hB : 0 < B) (htrace : C.trace ≤ B)
    (x : ι → ℝ) : centeredGaussianPDF C x ≤
      (Real.sqrt d)⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹)^Fintype.card ι *
        Real.exp (-(∑ i, x i^2)/(2*B)) := by
  have hn : 0 ≤ x ⬝ᵥ (C⁻¹ *ᵥ x) := by
    rw [← sum_sq_inv_sqrt_mulVec_eq hC.posSemidef]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hq := (sum_sq_le_trace_mul_inverse_quadratic hC x).trans
    (mul_le_mul_of_nonneg_right htrace hn)
  have he : (∑ i, x i^2)/(2*B) ≤ (x ⬝ᵥ (C⁻¹ *ᵥ x))/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    convert hq using 1
    ring
  have hi : (Real.sqrt C.det)⁻¹ ≤ (Real.sqrt d)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (Real.sqrt_pos.2 hd) (Real.sqrt_le_sqrt hdet)
  unfold centeredGaussianPDF
  exact mul_le_mul (mul_le_mul_of_nonneg_right hi (by positivity))
    (Real.exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg he)) (by positivity) (by positivity)

end KacLimitSet2611
