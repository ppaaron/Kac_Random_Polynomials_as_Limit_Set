import KacLimitSet2611.GaussianWeightedBulkBound
import KacLimitSet2611.GaussianBlockCountMGF
import KacLimitSet2611.PositiveBlockDeterminant
import KacLimitSet2611.GaussianGridFredholmLimit
import KacLimitSet2611.WienerHopfPressure
import KacLimitSet2611.LogPolynomialCorrection

/-! A fixed equal-length partition admits the sum of the scalar pressures
as an upper bound on its joint pressure. -/
open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Matrix BigOperators Topology

namespace KacLimitSet2611

theorem weightedGridTiltRoot_coefficient (θ : ℝ) (hθ : 0≤θ) :
    (2*weightedGridTiltRoot θ*bulkScale (weightedGridTiltRoot θ))^2 = Real.exp (2*θ)-1 := by
  have hd : weightedGridTiltRoot θ ^ 2 = (Real.exp θ-1)/2 :=
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr (Real.one_le_exp hθ)) (by norm_num))
  rw [mul_pow,mul_pow,bulkScale_sq,hd,show 2*θ=θ+θ by ring,Real.exp_add]
  ring

theorem weightedSymBulkMatrix_restrict_const {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℝ) (d : ι → ℝ)
    (e : κ → ι) (he : Function.Injective e) (v : ℝ) (hd : ∀ i, d (e i)=v) :
    (weightedSymBulkMatrix A d).submatrix e e =
      1+(2*v*bulkScale v)^2 • A.submatrix e e := by
  ext i j
  simp only [weightedSymBulkMatrix,submatrix_apply,Matrix.add_apply,mul_diagonal,diagonal_mul,
    smul_apply,smul_eq_mul,hd,Matrix.one_apply,he.eq_iff]
  ring

private theorem finite_abs_le_sum {ι : Type*} [Fintype ι] (d : ι → ℝ) (i : ι) :
    |d i|≤∑ j, |d j| := by
  classical
  exact Finset.single_le_sum (f := fun j => |d j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)

theorem gaussianBlockWeightedCount_mgf_sq_le_Fredholm_partition {k : ℕ} (hk : 0<k)
    (θ : Fin k → ℝ) (hθ : ∀ b, 0≤θ b) :
    ∃ C>0, ∀ L>0,
      (mgf (gaussianBlockWeightedCount L k θ) gaussianCoefficientMeasure 1)^2 ≤
        (∏ b, whFredholmKernelSeries (L/k) (Real.exp (2*θ b)-1))*(C*(1+L)^(3*(k+k))) := by
  let d₀ (b : Fin k) := weightedGridTiltRoot (θ b)
  let D₀ := 1+∑ b, |d₀ b|
  have hD₀ : 1≤D₀ := le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have hd (b : Fin k) : |d₀ b|≤D₀ :=
    (finite_abs_le_sum d₀ b).trans (by dsimp only [D₀]; linarith)
  let C := blockCorrectionConstant k (weightedGridControl D₀)
  have hC : 1≤weightedGridControl D₀ := by
    unfold weightedGridControl
    have hD : 0≤D₀ := zero_le_one.trans hD₀
    nlinarith [sq_nonneg D₀, mul_nonneg hD (sq_nonneg D₀)]
  have hCp : 0<C := blockCorrectionConstant_pos k hC
  refine ⟨C,hCp,?_⟩
  intro L hL
  let ℓ := L/k
  have hℓ : 0<ℓ := div_pos hL (Nat.cast_pos.mpr hk)
  let δ (n : ℕ) := gaussianGridStep 0 ℓ n
  let q (b : Fin k) := Real.exp (2*θ b)-1
  let e (n : ℕ) := equalBlockCellEquiv k (n+1)
  let x (n : ℕ) := equalBlockUniformNodes L k n
  let T (n : ℕ) := (gaussianDiscreteWienerHopfMatrix (x n)).submatrix (e n) (e n)
  let d (n : ℕ) (p : EqualBlockCells k (n+1)) := d₀ p.2
  let A (n : ℕ) := weightedSymBulkMatrix (T n) (d n)
  let M (n : ℕ) := mgf (gaussianWeightedSignValue (fun i => x n i.castSucc)
    (fun i => x n i.succ) (fun i => θ ((e n).symm i).2)) gaussianCoefficientMeasure 1
  let B (n : ℕ) (b : Fin k) := 1+q b • gaussianDiscreteWienerHopfMatrix (gaussianUniformNodes ℓ n)
  let K := C*(1+L)^(3*(k+k))
  let D₁ := ∑ b, |2*d₀ b*bulkScale (d₀ b)|
  have hD₁ : 0≤D₁ := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  let γ (n : ℕ) := L*δ n/Real.pi
  have hγ (n : ℕ) : 0≤γ n :=
    div_nonneg (mul_nonneg hL.le (gaussianGridStep_pos hℓ n).le) Real.pi_pos.le
  have hγt : Tendsto (fun n => γ n*D₁^2) atTop (𝓝 (0:ℝ)) := by
    simpa only [δ,γ,mul_zero,zero_div,zero_mul] using
      (((tendsto_gaussianGridStep 0 ℓ).const_mul L).div_const Real.pi).mul_const (D₁^2)
  have hev : ∀ᶠ n in atTop, (M n)^2≤(∏ b, (B n b).det)*K := by
    filter_upwards [(tendsto_order.mp hγt).2 (1/2) (by norm_num)] with n hn
    obtain ⟨ht,hlow⟩ := equalBlockUniform_scalar_quadratic hL hk n
    have hco : ∀ v, (1/2:ℝ)*(euclideanVectorNorm v)^2≤v ⬝ᵥ A n *ᵥ v :=
      weightedSymBulkMatrix_coercive (T n) (d n) (hγ n) hD₁ hlow
        (fun p => finite_abs_le_sum (fun b => 2*d₀ b*bulkScale (d₀ b)) p.2) hn.le
    have hA : (A n).PosDef := weightedSymBulkMatrix_posDef (T n) ht (d n) hco
    have h₁ := gaussianWeightedGrid_mgf_sq_le_block_bulk (x n)
      (equalBlockUniformNodes_mono hL hk n) θ hθ (gaussianGridStep_pos hℓ n).le
      (equalBlockUniform_step_mul_cells hk L n) (equalBlockUniformNodes_succ_sub L k n) hD₀ hd ht hco
    have h₂ := posDef_det_le_prod_block_det (A n) hA
    have hB (b : Fin k) : (A n).submatrix (fun i => (i,b)) (fun i => (i,b)) = B n b := by
      change (weightedSymBulkMatrix (T n) (d n)).submatrix (fun i => (i,b)) (fun i => (i,b)) = _
      rw [weightedSymBulkMatrix_restrict_const _ _ _ (fun i j he => congrArg Prod.fst he)
        (d₀ b) (fun _ => rfl),show (T n).submatrix (fun i => (i,b)) (fun i => (i,b)) =
          gaussianDiscreteWienerHopfMatrix (gaussianUniformNodes ℓ n) from equalBlockUniform_scalar_diagonal b,
        weightedGridTiltRoot_coefficient (θ b) (hθ b)]
    simp only [hB] at h₂
    exact h₁.trans (mul_le_mul_of_nonneg_right h₂ (mul_nonneg hCp.le (by positivity)))
  have hM := (tendsto_gaussianWeightedUniformGrid_mgf hL hk θ hθ).pow 2
  have hT : Tendsto (fun n => ∏ b, (B n b).det) atTop
      (𝓝 (∏ b, whFredholmKernelSeries ℓ (q b))) :=
    tendsto_finset_prod _ (fun b _ => tendsto_gaussianGrid_scalar_det hℓ (q b))
  exact le_of_tendsto_of_tendsto hM (hT.mul_const K) hev

theorem eventually_gaussianBlockWeightedCount_cgf_div_le {k : ℕ} (hk : 0<k)
    (θ : Fin k → ℝ) (hθ : ∀ b, 0≤θ b) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ L : ℝ in atTop,
      cgf (gaussianBlockWeightedCount L k θ) gaussianCoefficientMeasure 1/L ≤
        (∑ b, kacPressure (θ b))/k+ε := by
  obtain ⟨C,hC,h⟩ := gaussianBlockWeightedCount_mgf_sq_le_Fredholm_partition hk θ hθ
  let p (b : Fin k) (L : ℝ) := whFredholmKernelSeries (L/k) (Real.exp (2*θ b)-1)
  let m := 3*(k+k)
  have hkr : (0:ℝ)<k := Nat.cast_pos.mpr hk
  have hscale : Tendsto (fun L : ℝ => L/(k:ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun r => ⟨r*k,fun L hL => (le_div_iff₀ hkr).mpr hL⟩)
  have hp (b : Fin k) : Tendsto (fun L => Real.log (p b L)/L) atTop
      (𝓝 (2*kacPressure (θ b)/k)) := by
    apply (((whLogDet_pressure_tilt (θ b)).comp hscale).div_const (k:ℝ)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    dsimp only [Function.comp_apply,p]
    field_simp [hkr.ne',hL.ne']
  have hs := tendsto_finset_sum Finset.univ (fun b _ => hp b)
  have hc : Tendsto (fun L : ℝ => (Real.log C+(m:ℝ)*Real.log (1+L))/L) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun L : ℝ => Real.log C/L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [add_div,mul_div_assoc,mul_zero,add_zero] using
      h₁.add (tendsto_log_one_add_div_atTop.const_mul (m:ℝ))
  have htc := hs.add hc
  rw [add_zero,←Finset.sum_div,←Finset.mul_sum] at htc
  have hε' : 2*((∑ b, kacPressure (θ b))/k)+2*ε >
      (2*(∑ b, kacPressure (θ b)))/k := by rw [mul_div_assoc]; linarith
  filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_order.mp htc).2 _ hε'] with L hL hsmall
  have hP (b : Fin k) : 0<p b L := whFredholmKernelSeries_pos _ _ (div_nonneg hL.le hkr.le)
    (by linarith [Real.exp_pos (2*θ b)])
  have hM := gaussianBlockWeightedCount_mgf_pos hL hk θ hθ
  have hlog := Real.log_le_log (sq_pos_of_pos hM) (h L hL)
  change Real.log ((mgf (gaussianBlockWeightedCount L k θ) gaussianCoefficientMeasure 1)^2) ≤
    Real.log ((∏ b, p b L)*(C*(1+L)^m)) at hlog
  rw [Real.log_pow,Real.log_mul (Finset.prod_ne_zero_iff.mpr (fun b _ => (hP b).ne'))
      (by positivity),Real.log_mul hC.ne' (by positivity),
    Real.log_prod (fun b _ => (hP b).ne')] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog hL.le
  rw [add_div,Finset.sum_div,mul_div_assoc] at hdiv
  unfold cgf
  norm_num at hdiv
  linarith

end KacLimitSet2611
