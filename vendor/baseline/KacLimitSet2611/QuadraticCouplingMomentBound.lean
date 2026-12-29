import Mathlib

/-! Bound a quadratic coupling error using a central pointwise error,
an exceptional probability and a fourth moment. -/
open MeasureTheory Set

namespace KacLimitSet2611

theorem sub_pow_four_le_eight_mul (x y : ℝ) :
    (x-y)^4≤8*(x^4+y^4) := by
  have hD : |x-y|≤|x|+|y| := abs_sub _ _
  have hs (a b : ℝ) : (a+b)^2≤2*(a^2+b^2) := by nlinarith only [sq_nonneg (a-b)]
  have hAbs (z : ℝ) : |z|^4=z^4 := by
    calc
      _ = (|z|^2)^2 := by ring
      _ = (z^2)^2 := by rw [sq_abs]
      _ = _ := by ring
  rw [←hAbs (x-y),←hAbs x,←hAbs y]
  calc
    _ ≤ (|x|+|y|)^4 := pow_le_pow_left₀ (abs_nonneg _) hD _
    _ = ((|x|+|y|)^2)^2 := by ring
    _ ≤ (2*(|x|^2+|y|^2))^2 := pow_le_pow_left₀ (sq_nonneg _) (hs _ _) _
    _ ≤ _ := by
      have h := hs (|x|^2) (|y|^2)
      nlinarith only [h]

theorem integrable_sub_pow_four_and_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hXI : Integrable (fun ω => (X ω)^4) μ) (hYI : Integrable (fun ω => (Y ω)^4) μ) :
    Integrable (fun ω => (X ω-Y ω)^4) μ ∧
      (∫ ω,(X ω-Y ω)^4 ∂μ)≤8*((∫ ω,(X ω)^4 ∂μ)+(∫ ω,(Y ω)^4 ∂μ)) := by
  have he (ω : Ω) := sub_pow_four_le_eight_mul (X ω) (Y ω)
  have hE := (hXI.add hYI).const_mul (8:ℝ)
  have h₀ (ω : Ω) : 0≤(X ω-Y ω)^4 := by positivity
  have hI : Integrable (fun ω => (X ω-Y ω)^4) μ := by
    refine hE.mono' (((hX.sub hY).pow_const 4).aestronglyMeasurable) (ae_of_all _ (fun ω => ?_))
    rw [Real.norm_of_nonneg (h₀ ω)]
    exact he ω
  refine ⟨hI,?_⟩
  have h := integral_mono hI hE he
  rw [integral_const_mul] at h
  simp only [Pi.add_apply] at h
  rwa [integral_add hXI hYI] at h

theorem quadratic_coupling_error_le_of_exception
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (h4 : Integrable (fun ω => (X ω-Y ω)^4) μ)
    (B : Set Ω) (hB : MeasurableSet B)
    {e M : ℝ} (hM : 0 < M)
    (hgood : ∀ ω,ω∉B → |X ω-Y ω|≤e) :
    (∫ ω,(X ω-Y ω)^2 ∂μ) ≤
      e^2+M^2*μ.real B+(∫ ω,(X ω-Y ω)^4 ∂μ)/M^2 := by
  let d (ω : Ω) := X ω-Y ω
  let I := B.indicator (fun _ : Ω => M^2)
  have hI : Integrable I μ := (integrable_const _).indicator hB
  have hD : Integrable (fun ω => (d ω)^2) μ := by
    refine ((integrable_const (1:ℝ)).add h4).mono'
      (((hX.sub hY).pow_const 2).aestronglyMeasurable)
      (ae_of_all _ (fun ω => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change (d ω)^2≤1+(d ω)^4
    nlinarith only [sq_nonneg ((d ω)^2-1/2)]
  have hs (ω : Ω) : (d ω)^2≤e^2+I ω+(d ω)^4/M^2 := by
    by_cases hb : ω∈B
    · simp only [I, Set.indicator_of_mem hb]
      by_cases h : |d ω|≤M
      · have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
        rw [sq_abs] at hh
        have hp : 0≤(d ω)^4/M^2 := by positivity
        linarith only [hh,hp,sq_nonneg e]
      · have hd : M≤|d ω| := le_of_lt (lt_of_not_ge h)
        have hD := pow_le_pow_left₀ hM.le hd 2
        rw [sq_abs] at hD
        have he := mul_le_mul_of_nonneg_left hD (sq_nonneg (d ω))
        have hh : (d ω)^2≤(d ω)^4/M^2 := (le_div_iff₀ (pow_pos hM _)).mpr
          (he.trans_eq (by ring))
        linarith only [hh,sq_nonneg e,sq_nonneg M]
    · simp only [I, Set.indicator_of_notMem hb]
      have hh := pow_le_pow_left₀ (abs_nonneg _) (hgood ω hb) 2
      change |d ω|^2≤e^2 at hh
      rw [sq_abs] at hh
      have hp : 0≤(d ω)^4/M^2 := by positivity
      linarith only [hh,hp]
  have hE : Integrable (fun ω => e^2+I ω+(d ω)^4/M^2) μ :=
    ((integrable_const _).add hI).add (h4.div_const _)
  have h := integral_mono hD hE hs
  have hi : (∫ ω,I ω ∂μ)=M^2*μ.real B := by
    unfold I
    rw [integral_indicator hB,integral_const,smul_eq_mul,measureReal_restrict_apply MeasurableSet.univ,
      univ_inter,mul_comm]
  have hLeft : Integrable (fun ω => e^2 + I ω) μ := (integrable_const _).add hI
  have hRight : Integrable (fun ω => (d ω)^4/M^2) μ := h4.div_const _
  rw [integral_add hLeft hRight,
    integral_add (f:=fun _ : Ω => e^2) (g:=I) (integrable_const _) hI,
    integral_const,integral_div,hi] at h
  simpa only [probReal_univ,one_smul] using h

end KacLimitSet2611

