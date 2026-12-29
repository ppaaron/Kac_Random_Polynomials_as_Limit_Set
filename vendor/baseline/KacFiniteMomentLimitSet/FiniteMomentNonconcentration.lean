import KacFiniteMomentLimitSet.PowerMomentTruncation

set_option autoImplicit false

/-! A centered variance-one coefficient has two separated sets of
positive mass. This gives a uniform one-coordinate concentration gap. -/
open Filter MeasureTheory Set

namespace KacFiniteMomentLimitSet

private theorem integral_sq_eq_zero_of_ae_zero {ν : Measure ℝ}
    (h : ∀ᵐ x ∂ν, x=0) : (∫ x : ℝ, x^2 ∂ν)=0 := by
  calc
    _ = ∫ _ : ℝ, (0:ℝ) ∂ν := integral_congr_ae (h.mono (fun x hx => by simp [hx]))
    _ = 0 := integral_zero _ _

theorem coefficient_pos_neg_mass_ne_zero_of_integrable {ν : Measure ℝ}
    (hId : Integrable (fun x : ℝ => x) ν) (hmean : (∫ x : ℝ, x ∂ν)=0)
    (hvar : (∫ x : ℝ, x^2 ∂ν)=1) :
    ν (Ioi 0) ≠ 0 ∧ ν (Iio 0) ≠ 0 := by
  have hI := hId
  constructor
  · intro h
    have hn : ∀ᵐ x ∂ν, 0 ≤ -x := by
      apply ae_iff.mpr
      simpa only [not_le,neg_lt_zero,mem_Ioi] using h
    have hE := integral_eq_zero_iff_of_nonneg_ae hn hI.neg
    have hz := hE.mp (by rw [integral_neg,hmean,neg_zero])
    have hh := integral_sq_eq_zero_of_ae_zero (hz.mono (fun x hx => by
      change -x=0 at hx
      linarith))
    rw [hvar] at hh
    exact one_ne_zero hh
  · intro h
    have hn : ∀ᵐ x ∂ν, 0 ≤ x := ae_iff.mpr (by simpa only [not_le,mem_Iio] using h)
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn hI).mp hmean
    have hh := integral_sq_eq_zero_of_ae_zero (hz.mono (fun x hx => hx))
    rw [hvar] at hh
    exact one_ne_zero hh

private theorem exists_nonzero_positive_tail {ν : Measure ℝ} (h : ν (Ioi 0) ≠ 0) :
    ∃ a : ℝ, 0<a ∧ ν (Ici a) ≠ 0 := by
  let s (n : ℕ) := ((n:ℝ)+1)⁻¹
  have hs (n : ℕ) : 0 < s n := by unfold s; positivity
  have he : (⋃ n, Ici (s n)) = Ioi (0:ℝ) := by
    ext x
    constructor
    · intro h
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact (hs n).trans_le hn
    · intro hx
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0<x from hx)
      exact mem_iUnion.mpr ⟨n,by simpa only [s,one_div] using hn.le⟩
  obtain ⟨k,hk⟩ := exists_measure_pos_of_not_measure_iUnion_null (by rwa [he])
  exact ⟨s k,hs k,hk.ne'⟩

private theorem exists_nonzero_negative_tail {ν : Measure ℝ} (h : ν (Iio 0) ≠ 0) :
    ∃ b : ℝ, 0<b ∧ ν (Iic (-b)) ≠ 0 := by
  let s (n : ℕ) := ((n:ℝ)+1)⁻¹
  have hs (n : ℕ) : 0 < s n := by unfold s; positivity
  have he : (⋃ n, Iic (-s n)) = Iio (0:ℝ) := by
    ext x
    constructor
    · intro h
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact (show x≤ -s n from hn).trans_lt (neg_lt_zero.mpr (hs n))
    · intro hx
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (neg_pos.mpr (show x<0 from hx))
      have hnn : s n ≤ -x := by simpa only [s,one_div] using hn.le
      exact mem_iUnion.mpr ⟨n,by simpa only [neg_neg] using neg_le_neg hnn⟩
  obtain ⟨k,hk⟩ := exists_measure_pos_of_not_measure_iUnion_null (by rwa [he])
  exact ⟨s k,hs k,hk.ne'⟩

theorem exists_coefficient_interval_nonconcentration_of_integrable {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hId : Integrable (fun x : ℝ => x) ν) (hmean : (∫ x : ℝ, x ∂ν)=0)
    (hvar : (∫ x : ℝ, x^2 ∂ν)=1) :
    ∃ (r p : ℝ), 0<r ∧ 0<p ∧ p<1 ∧ ∀ z : ℝ, ν.real (Icc (z-r) (z+r))≤1-p := by
  obtain ⟨hpos,hneg⟩ := coefficient_pos_neg_mass_ne_zero_of_integrable hId hmean hvar
  obtain ⟨a,ha,hA⟩ := exists_nonzero_positive_tail hpos
  obtain ⟨b,hb,hB⟩ := exists_nonzero_negative_tail hneg
  let r := min a b/2
  let p := min (ν.real (Ici a)) (ν.real (Iic (-b)))/2
  have hAr : 0 < ν.real (Ici a) := ENNReal.toReal_pos hA (measure_ne_top _ _)
  have hBr : 0 < ν.real (Iic (-b)) := ENNReal.toReal_pos hB (measure_ne_top _ _)
  have hr : 0<r := div_pos (lt_min ha hb) (by norm_num)
  have hp : 0<p := div_pos (lt_min hAr hBr) (by norm_num)
  have hpa : p≤ν.real (Ici a)/2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hpb : p≤ν.real (Iic (-b))/2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hp₁ : p<1 := by linarith only [hpa, (measureReal_le_one : ν.real (Ici a)≤1)]
  have hra : r<a := by
    have h := min_le_left a b
    unfold r
    linarith
  have hrb : r<b := by
    have h := min_le_right a b
    unfold r
    linarith
  refine ⟨r,p,hr,hp,hp₁,?_⟩
  intro z
  rcases le_total z 0 with hz | hz
  · have hd : Disjoint (Icc (z-r) (z+r)) (Ici a) := by
      rw [Set.disjoint_left]
      intro x hx hy
      have hh : x≤z+r := hx.2
      have hh' : a≤x := hy
      linarith only [hh,hh',hz,hra]
    have h := measureReal_union (μ := ν) hd measurableSet_Ici
    have h₁ : ν.real (Icc (z-r) (z+r) ∪ Ici a) ≤ 1 := measureReal_le_one
    linarith only [h,h₁,hAr,hpa]
  · have hd : Disjoint (Icc (z-r) (z+r)) (Iic (-b)) := by
      rw [Set.disjoint_left]
      intro x hx hy
      have hh : z-r≤x := hx.1
      have hh' : x≤ -b := hy
      linarith only [hh,hh',hz,hrb]
    have h := measureReal_union (μ := ν) hd measurableSet_Iic
    have h₁ : ν.real (Icc (z-r) (z+r) ∪ Iic (-b)) ≤ 1 := measureReal_le_one
    linarith only [h,h₁,hBr,hpb]

end KacFiniteMomentLimitSet

