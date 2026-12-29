import KacChapterSeven.UnitStages

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem normal_pdf_bound (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one]
  have h : 1 ≤ √(2*π) := Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
  exact mul_le_one₀ (inv_le_one_of_one_le₀ h) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by norm_num)))

theorem normal_interval_bound (a b : ℝ) (h : b - a ≤ 1/2) :
    gaussianReal 0 1 (Icc a b) ≤ ENNReal.ofReal (1-1/2) := by
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero]
  apply ENNReal.ofReal_le_ofReal
  have ht : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict (Icc a b)) := integrable_const _
  refine (integral_mono (integrable_gaussianPDFReal 0 1).integrableOn ht normal_pdf_bound).trans ?_
  rw [setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Icc]
  exact max_le (by linarith) (by norm_num)

def intervalRadius (V : ℝ) := 1 / (4*√V)

theorem unit_interval_gap {h L : Path} (hp : SparseParameters h L)
    {s : ℕ} {V : ℝ} (hv : Vstage h s ≤ V) (z : ℝ) :
    (unitLaw h L s).real (Icc (z-intervalRadius V) (z+intervalRadius V)) ≤ 1-1/2 := by
  letI := product_probability hp
  have hpos := zero_lt_one.trans_le (Vstage_lower hp s)
  have hv' := hpos.trans_le hv
  let r := intervalRadius V
  let B := Icc (z-r) (z+r)
  have hm : MeasurableSet B := measurableSet_Icc
  apply ENNReal.toReal_le_of_le_ofReal (by norm_num)
  change ((layerSpaceLaw h L).map (unitValue h s)) B ≤ _
  rw [Measure.map_apply (measurable_unit h s) hm]
  change ((gaussianReal 0 1).prod (sparseProduct h L)) _ ≤ _
  rw [Measure.prod_apply_symm (hm.preimage (measurable_unit h s))]
  apply le_trans (b := ∫⁻ _ : Path, ENNReal.ofReal (1-1/2) ∂sparseProduct h L)
  · apply lintegral_mono
    intro y
    let A := partialLayers s y
    let b := √(Vstage h s)
    have hb := Real.sqrt_pos_of_pos hpos
    apply le_trans (b := gaussianReal 0 1 (Icc ((z-r)*b-A) ((z+r)*b-A)))
    · apply measure_mono
      intro x hx
      change (x+A)/b ∈ Icc (z-r) (z+r) at hx
      constructor <;> linarith only [(le_div_iff₀ hb).mp hx.1,(div_le_iff₀ hb).mp hx.2]
    · apply normal_interval_bound
      have hle : r*b ≤ 1/4 := by
        unfold r b intervalRadius
        rw [one_div,inv_mul_le_iff₀ (by positivity)]
        linarith only [Real.sqrt_le_sqrt hv]
      linarith only [hle]
  · simp

end KacChapterSeven
