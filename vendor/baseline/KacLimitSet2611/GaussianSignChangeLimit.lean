import KacLimitSet2611.CenteredGaussianDensity
import KacLimitSet2611.SignChangeGeometry

/-! Dominated convergence for Gaussian densities over the normalized sign-change region. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped ENNReal BigOperators Topology

namespace KacLimitSet2611

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def signChangeBox (h : ι → ℝ) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {p | ∀ i, p.1 i * (p.1 i + h i * p.2 i) < 0}

omit [DecidableEq ι] in
theorem measurableSet_signChangeBox (h : ι → ℝ) : MeasurableSet (signChangeBox h) := by
  rw [show signChangeBox h = ⋂ i, {p : (ι → ℝ) × (ι → ℝ) |
    p.1 i * (p.1 i + h i * p.2 i) < 0} from by ext p; simp [signChangeBox]]
  exact MeasurableSet.iInter (fun _ => measurableSet_lt (by fun_prop) measurable_const)

noncomputable def gaussianSignChangeIntegral (C : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (h : ι → ℝ) : ℝ≥0∞ :=
  ∫⁻ p in signChangeBox (fun _ => 1),
    ENNReal.ofReal (centeredGaussianPDF C (Sum.elim (fun i => h i * p.1 i) p.2)) ∂(volume.prod volume)

omit [Fintype ι] [DecidableEq ι] in
private theorem continuous_signChange_point (h : ι → ℝ) :
    Continuous (fun p : (ι → ℝ) × (ι → ℝ) => Sum.elim (fun i => h i * p.1 i) p.2) := by
  apply continuous_pi
  intro i
  cases i with
  | inl i => exact continuous_const.mul ((continuous_apply i).comp continuous_fst)
  | inr i => exact (continuous_apply i).comp continuous_snd

theorem gaussianSignChangeIntegral_zero (C : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    gaussianSignChangeIntegral C 0 =
      ∫⁻ y : ι → ℝ, ENNReal.ofReal (centeredGaussianPDF C (Sum.elim (fun _ => 0) y)) *
        (∏ i, ENNReal.ofReal |y i|) := by
  have h : Continuous (fun y : ι → ℝ => Sum.elim (fun _ : ι => (0 : ℝ)) y) := by
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact continuous_const
    | inr i => exact continuous_apply i
  have hm := ((continuous_centeredGaussianPDF C).comp h).measurable.ennreal_ofReal
  simpa only [gaussianSignChangeIntegral, signChangeBox, one_mul, Pi.zero_apply, zero_mul] using
    lintegral_normalized_sign_change_box hm

omit [DecidableEq ι] in
theorem lintegral_signChange_gaussian_majorant_lt_top (a A : ℝ) (ha : 0 < a) (hA : 0 ≤ A) :
    (∫⁻ p in signChangeBox (fun _ : ι => 1),
      ENNReal.ofReal (A * Real.exp (-a * ∑ i, p.2 i ^ 2)) ∂(volume.prod volume)) < ∞ := by
  let g (y : ι → ℝ) := ENNReal.ofReal (A * Real.exp (-a * ∑ i, y i ^ 2))
  have hg : Measurable g := by
    have h : Continuous (fun y : ι → ℝ => ∑ i, y i ^ 2) :=
      continuous_finset_sum _ (fun i _ => (continuous_apply i).pow 2)
    exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul h))).measurable.ennreal_ofReal
  have he := lintegral_normalized_sign_change_box hg
  change (∫⁻ p in signChangeBox (fun _ : ι => 1), g p.2 ∂(volume.prod volume)) < ∞
  simp only [signChangeBox, one_mul]
  rw [he]
  have hp (y : ι → ℝ) :
      g y * (∏ i, ENNReal.ofReal |y i|) =
        ENNReal.ofReal (A * ∏ i, |y i| * Real.exp (-a * y i ^ 2)) := by
    dsimp only [g]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => abs_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg hA (Real.exp_pos _).le),
      Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
    congr 1
    ring
  simp_rw [hp]
  have hi : Integrable (fun y : ι → ℝ => A * ∏ i, |y i| * Real.exp (-a * y i ^ 2)) := by
    have h1 : Integrable (fun x : ℝ => |x| * Real.exp (-a * x ^ 2)) := by
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using
        (integrable_mul_exp_neg_mul_sq ha).norm
    rw [volume_pi]
    exact (Integrable.fintype_prod (fun _ : ι => h1)).const_mul A
  have hnn : ∀ᵐ y : ι → ℝ ∂volume, 0 ≤ A * ∏ i, |y i| * Real.exp (-a * y i ^ 2) :=
    Eventually.of_forall (fun _ => by positivity)
  exact (hasFiniteIntegral_iff_ofReal hnn).mp hi.hasFiniteIntegral

private theorem centeredGaussianPDF_split_le {C : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hC : C.PosDef)
    {d B : ℝ} (hd : 0 < d) (hdet : d ≤ C.det) (hB : 0 < B) (htrace : C.trace ≤ B)
    (v y : ι → ℝ) : centeredGaussianPDF C (Sum.elim v y) ≤
      ((Real.sqrt d)⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹)^Fintype.card (ι ⊕ ι)) *
        Real.exp (-(2*B)⁻¹ * ∑ i, y i ^ 2) := by
  let x := Sum.elim v y
  apply (centeredGaussianPDF_le_of_det_trace hC hd hdet hB htrace x).trans
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hs : (∑ i, y i ^ 2) ≤ ∑ i, x i ^ 2 := by
    rw [Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  calc
    -(∑ i, x i^2)/(2*B) = -(2*B)⁻¹ * ∑ i, x i^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonpos_left hs (neg_nonpos.mpr (inv_nonneg.mpr (by positivity)))

theorem gaussianSignChangeIntegral_lt_top {C : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    (hC : C.PosDef) (h : ι → ℝ) : gaussianSignChangeIntegral C h < ∞ := by
  let B := |C.trace| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have htrace : C.trace ≤ B := (le_abs_self _).trans (by dsimp [B]; linarith)
  let A := (Real.sqrt C.det)⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹)^Fintype.card (ι ⊕ ι)
  unfold gaussianSignChangeIntegral
  calc
    _ ≤ (∫⁻ p in signChangeBox (fun _ : ι => 1),
        ENNReal.ofReal (A * Real.exp (-(2*B)⁻¹ * ∑ i, p.2 i ^ 2)) ∂(volume.prod volume)) := by
      apply lintegral_mono
      intro p
      exact ENNReal.ofReal_le_ofReal (centeredGaussianPDF_split_le hC hC.det_pos le_rfl hB htrace
        (fun i => h i * p.1 i) p.2)
    _ < ∞ := lintegral_signChange_gaussian_majorant_lt_top ((2*B)⁻¹) A (by positivity) (by dsimp [A]; positivity)

set_option maxHeartbeats 600000 in
theorem tendsto_gaussianSignChangeIntegral {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {C₀ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} {C : α → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    {h₀ : ι → ℝ} {h : α → ι → ℝ}
    (hC₀ : C₀.PosDef) (hC : Tendsto C l (𝓝 C₀)) (hpsd : ∀ᶠ t in l, (C t).PosSemidef)
    (hh : Tendsto h l (𝓝 h₀)) :
    Tendsto (fun t => gaussianSignChangeIntegral (C t) (h t)) l
      (𝓝 (gaussianSignChangeIntegral C₀ h₀)) := by
  let d := C₀.det / 2
  let B := |C₀.trace| + 1
  let A := (Real.sqrt d)⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹)^Fintype.card (ι ⊕ ι)
  have hd : 0 < d := half_pos hC₀.det_pos
  have hB : 0 < B := by dsimp [B]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hdet : ∀ᶠ t in l, d < (C t).det := by
    have ht := (continuous_id.matrix_det.continuousAt (x := C₀)).tendsto.comp hC
    exact (tendsto_order.mp ht).1 d (half_lt_self hC₀.det_pos)
  have htrace : ∀ᶠ t in l, (C t).trace < B := by
    have hc : Continuous (Matrix.trace : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ → ℝ) :=
      continuous_finset_sum _ (fun i _ => (continuous_apply i).comp (continuous_apply i))
    have ht := hc.continuousAt.tendsto.comp hC
    exact (tendsto_order.mp ht).2 B (by dsimp [B]; linarith [le_abs_self C₀.trace])
  let a := (2*B)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  unfold gaussianSignChangeIntegral
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun p : (ι → ℝ) × (ι → ℝ) => ENNReal.ofReal (A * Real.exp (-a * ∑ i, p.2 i ^ 2)))
    (Eventually.of_forall (fun t => ((continuous_centeredGaussianPDF (C t)).comp
      (continuous_signChange_point (h t))).measurable.ennreal_ofReal)) ?_ ?_ ?_
  · filter_upwards [hpsd,hdet,htrace] with t hpt hdt hbt
    apply Eventually.of_forall
    intro p
    have hpd := hpt.posDef_iff_det_ne_zero.mpr (hd.trans hdt).ne'
    exact ENNReal.ofReal_le_ofReal
      (centeredGaussianPDF_split_le hpd hd hdt.le hB hbt.le (fun i => h t i * p.1 i) p.2)
  · exact (lintegral_signChange_gaussian_majorant_lt_top a A ha hA).ne
  · apply Eventually.of_forall
    intro p
    have hx : Tendsto (fun t => Sum.elim (fun i => h t i * p.1 i) p.2) l
        (𝓝 (Sum.elim (fun i => h₀ i * p.1 i) p.2)) := by
      apply tendsto_pi_nhds.mpr
      intro i
      cases i with
      | inl i => exact ((tendsto_pi_nhds.mp hh) i).mul_const (p.1 i)
      | inr i => exact tendsto_const_nhds
    exact ENNReal.tendsto_ofReal (tendsto_centeredGaussianPDF hC₀.det_pos hC hx)

end KacLimitSet2611
