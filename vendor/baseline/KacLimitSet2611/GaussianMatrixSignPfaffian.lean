import KacLimitSet2611.GaussianOrderedSignPfaffian
import KacLimitSet2611.MatrixPfaffianLaplace
import KacLimitSet2611.OrderedMatrixPfaffian

/-! The actual Gaussian sign moments as matrix Pfaffians, including ordered
lists with repeated times. At a repeated time the upper triangular kernel
keeps its one-sided value. This convention is needed at adjacent grid cells. -/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

namespace KacLimitSet2611

theorem continuous_gaussianOrderedSignKernel :
    Continuous (fun p : ℝ × ℝ => gaussianOrderedSignKernel p.1 p.2) := by
  unfold gaussianOrderedSignKernel
  exact (Real.continuous_arctan.comp
    (Real.continuous_exp.comp (continuous_fst.sub continuous_snd))).const_mul _

@[simp] theorem gaussianOrderedSignKernel_diag (x : ℝ) : gaussianOrderedSignKernel x x = 1 := by
  rw [gaussianOrderedSignKernel, sub_self, Real.exp_zero, Real.arctan_one]
  field_simp [Real.pi_ne_zero]

theorem gaussianOrderedSignKernel_add_flip (x y : ℝ) :
    gaussianOrderedSignKernel x y + gaussianOrderedSignKernel y x = 2 := by
  have h : Real.exp (y-x) = (Real.exp (x-y))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
  simp only [gaussianOrderedSignKernel, h, Real.arctan_inv_of_pos (Real.exp_pos (x-y))]
  field_simp [Real.pi_ne_zero]
  ring

noncomputable def gaussianIndexedSignMatrix {ι : Type*} [LinearOrder ι] (v : ι → ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j => if i < j then gaussianOrderedSignKernel (v i) (v j)
    else if j < i then -gaussianOrderedSignKernel (v j) (v i) else 0

theorem gaussianIndexedSignMatrix_skew {ι : Type*} [LinearOrder ι] (v : ι → ℝ) :
    (gaussianIndexedSignMatrix v).transpose = -gaussianIndexedSignMatrix v := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [gaussianIndexedSignMatrix, hij, hij.asymm]
  · simp [gaussianIndexedSignMatrix]
  · simp [gaussianIndexedSignMatrix, hji, hji.asymm]

theorem continuous_gaussianIndexedSignMatrix_entry {ι : Type*} [LinearOrder ι] (i j : ι) :
    Continuous (fun v : ι → ℝ => gaussianIndexedSignMatrix v i j) := by
  have hc (a b : ι) : Continuous (fun v : ι → ℝ => gaussianOrderedSignKernel (v a) (v b)) := by
    have hf : Continuous (fun v : ι → ℝ => (v a,v b)) :=
      (continuous_apply a).prodMk (continuous_apply b)
    simpa only [Function.comp_def] using continuous_gaussianOrderedSignKernel.comp hf
  rcases lt_trichotomy i j with h | rfl | h
  · simpa only [gaussianIndexedSignMatrix, Matrix.of_apply, if_pos h] using hc i j
  · simpa only [gaussianIndexedSignMatrix, Matrix.of_apply, lt_irrefl, if_false] using
      (continuous_const : Continuous (fun _ : ι → ℝ => (0:ℝ)))
  · simpa only [gaussianIndexedSignMatrix, Matrix.of_apply, if_neg h.asymm, if_pos h] using (hc j i).neg

theorem continuous_shiftedGaussianSignMoment_zero {ι : Type*} [Fintype ι] :
    Continuous (fun v : ι → ℝ => shiftedGaussianSignMoment v 0) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  change Tendsto (fun w => ∫ ω, shiftedGaussianSignProduct w 0 ω ∂gaussianCoefficientMeasure)
    (𝓝 v) (𝓝 (∫ ω, shiftedGaussianSignProduct v 0 ω ∂gaussianCoefficientMeasure))
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · exact Eventually.of_forall (fun w => (measurable_shiftedGaussianSignProduct w 0).aestronglyMeasurable)
  · exact Eventually.of_forall (fun w => Eventually.of_forall (fun ω =>
      (Real.norm_eq_abs _).symm ▸ abs_shiftedGaussianSignProduct_le_one w 0 ω))
  · exact integrable_const _
  · filter_upwards [ae_all_iff.mpr (fun i : ι => gaussianRegularProcess_ne_zero_ae (v i))] with ω hω
    simp only [shiftedGaussianSignProduct, Pi.zero_apply, add_zero]
    apply tendsto_finset_prod _
    intro i _
    apply tendsto_realSign_of_nonzero _ (hω i)
    exact ((gaussianRegularProcess_continuous ω).tendsto (v i)).comp ((continuous_apply i).tendsto v)

theorem gaussianListSignMoment_ofFn {n : ℕ} (v : Fin n → ℝ) :
    gaussianListSignMoment (List.ofFn v) = shiftedGaussianSignMoment v 0 := by
  simp only [gaussianListSignMoment, shiftedGaussianSignMoment, shiftedGaussianSignProduct,
    List.map_ofFn, List.prod_ofFn, Function.comp_apply, Pi.zero_apply, add_zero]

theorem gaussianSignMoment_eq_matrixPfaffian_of_strictMono {k : ℕ} (v : Fin (2*k) → ℝ)
    (hv : StrictMono v) :
    shiftedGaussianSignMoment v 0 = matrixPfaffian (gaussianIndexedSignMatrix v) := by
  have hs : (List.ofFn v).Pairwise (· < ·) := List.pairwise_ofFn.mpr (fun _ _ hij => hv hij)
  rw [← gaussianListSignMoment_ofFn, gaussianListSignMoment_eq_orderedPfaffian _ hs,
    matrixPfaffian_eq_orderedPfaffian_ofFn _ (gaussianIndexedSignMatrix_skew v) _ v]
  intro i j hij
  simp only [gaussianIndexedSignMatrix, Matrix.of_apply, if_pos hij]

theorem gaussianSignMoment_eq_matrixPfaffian_of_monotone {k : ℕ} (v : Fin (2*k) → ℝ)
    (hv : Monotone v) :
    shiftedGaussianSignMoment v 0 = matrixPfaffian (gaussianIndexedSignMatrix v) := by
  let W (ε : ℝ) (i : Fin (2*k)) := v i + ε*(i.val:ℝ)
  have hW : Continuous W := continuous_pi (fun i => by
    dsimp only [W]
    fun_prop)
  have he : (fun ε => shiftedGaussianSignMoment (W ε) 0) =ᶠ[𝓝[>] (0:ℝ)]
      (fun ε => matrixPfaffian (gaussianIndexedSignMatrix (W ε))) := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0:ℝ))] with ε hε
    apply gaussianSignMoment_eq_matrixPfaffian_of_strictMono
    intro i j hij
    have hlt : (i.val:ℝ) < (j.val:ℝ) := by exact_mod_cast hij
    exact add_lt_add_of_le_of_lt (hv hij.le) (mul_lt_mul_of_pos_left hlt hε)
  have hleft := continuous_shiftedGaussianSignMoment_zero.comp hW
  have hright := (continuous_matrixPfaffian_of_skew gaussianIndexedSignMatrix
    gaussianIndexedSignMatrix_skew continuous_gaussianIndexedSignMatrix_entry).comp hW
  have hh := tendsto_nhds_unique_of_eventuallyEq
    (hleft.continuousAt.continuousWithinAt : ContinuousWithinAt _ (Set.Ioi (0:ℝ)) 0)
    (hright.continuousAt.continuousWithinAt : ContinuousWithinAt _ (Set.Ioi (0:ℝ)) 0) he
  have hw0 : W 0 = v := by funext i; simp [W]
  simpa only [Function.comp_apply, hw0] using hh

end KacLimitSet2611
