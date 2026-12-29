import Mathlib

/-! The equal-exponent finite Hölder bound, for nonnegative bounded
functions on a finite measure space. -/
open Filter MeasureTheory
open scoped BigOperators

namespace KacLimitSet2611

theorem integral_fin_prod_le_pow_integral_product {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {k : ℕ} (hk : 0 < k)
    (f : Fin k → Ω → ℝ) (hm : ∀ i, Measurable (f i))
    (h0 : ∀ i x, 0 ≤ f i x) (h1 : ∀ i x, f i x ≤ 1) :
    (∫ x, ∏ i : Fin k,f i x ∂μ) ≤
      ∏ i : Fin k,(∫ x,(f i x)^k ∂μ)^((k:ℝ)⁻¹) := by
  let A (i : Fin k) := ∫ x,(f i x)^k ∂μ
  let a (i : Fin k) := (A i)^((k:ℝ)⁻¹)
  have hk₀ : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hInt (i : Fin k) : Integrable (fun x => (f i x)^k) μ := by
    refine (integrable_const (1:ℝ)).mono' ((hm i).pow_const k).aestronglyMeasurable ?_
    exact ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (h0 i x) _)]
      exact pow_le_one₀ (h0 i x) (h1 i x))
  have hA (i : Fin k) : 0 ≤ A i := integral_nonneg (fun x => pow_nonneg (h0 i x) _)
  have ha (i : Fin k) : 0 ≤ a i := Real.rpow_nonneg (hA i) _
  change (∫ x, ∏ i : Fin k,f i x ∂μ) ≤ ∏ i : Fin k,a i
  by_cases hZero : ∃ i, A i=0
  · obtain ⟨i,hi⟩ := hZero
    have hF := (integral_eq_zero_iff_of_nonneg (fun x => pow_nonneg (h0 i x) k) (hInt i)).mp hi
    have hZ : (fun x => ∏ i : Fin k,f i x)=ᵐ[μ] 0 := by
      filter_upwards [hF] with x hx
      have hfx : f i x=0 := by
        by_contra hn
        exact pow_ne_zero k hn hx
      exact Finset.prod_eq_zero (Finset.mem_univ i) hfx
    rw [integral_congr_ae hZ]
    change (∫ _x : Ω, (0:ℝ) ∂μ) ≤ _
    rw [integral_zero]
    exact Finset.prod_nonneg (fun i _ => ha i)
  have hAp (i : Fin k) : 0 < A i := lt_of_le_of_ne (hA i) (fun hi => hZero ⟨i,hi.symm⟩)
  have hap (i : Fin k) : 0 < a i := Real.rpow_pos_of_pos (hAp i) _
  have haPow (i : Fin k) : (a i)^k=A i := by
    unfold a
    rw [←Real.rpow_natCast,←Real.rpow_mul (hA i),inv_mul_cancel₀ hk₀.ne',Real.rpow_one]
  let g (i : Fin k) (x : Ω) := f i x/a i
  have hg0 (i : Fin k) (x : Ω) : 0 ≤ g i x := div_nonneg (h0 i x) (ha i)
  have hIntG (i : Fin k) : Integrable (fun x => (g i x)^k) μ := by
    simpa only [g,div_pow] using (hInt i).div_const ((a i)^k)
  have hMeanG (i : Fin k) : (∫ x,(g i x)^k ∂μ)=1 := by
    simp only [g,div_pow,integral_div,haPow]
    change A i/A i=1
    exact div_self (hAp i).ne'
  have hprodF : Integrable (fun x => ∏ i : Fin k,f i x) μ := by
    refine (integrable_const (1:ℝ)).mono'
      (Finset.measurable_prod _ (fun i _ => hm i)).aestronglyMeasurable ?_
    exact ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Finset.prod_nonneg (fun i _ => h0 i x))]
      exact Finset.prod_le_one (fun i _ => h0 i x) (fun i _ => h1 i x))
  have hIntProdG : Integrable (fun x => ∏ i : Fin k,g i x) μ := by
    simpa only [g,Finset.prod_div_distrib] using hprodF.div_const (∏ i : Fin k,a i)
  have hw : ∑ _ : Fin k, ((k:ℝ)⁻¹)=1 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hk₀.ne']
  have hAM (x : Ω) : (∏ i : Fin k,g i x) ≤ ∑ i : Fin k,(k:ℝ)⁻¹*(g i x)^k := by
    have h := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin k))
      (fun _ => (k:ℝ)⁻¹) (fun i => (g i x)^k) (fun _ _ => inv_nonneg.mpr hk₀.le)
      hw (fun i _ => pow_nonneg (hg0 i x) _)
    have he (i : Fin k) : ((g i x)^k)^((k:ℝ)⁻¹)=g i x := by
      rw [←Real.rpow_natCast,←Real.rpow_mul (hg0 i x),mul_inv_cancel₀ hk₀.ne',Real.rpow_one]
    simpa only [he] using h
  have hIntSum : Integrable (fun x => ∑ i : Fin k,(k:ℝ)⁻¹*(g i x)^k) μ :=
    integrable_finset_sum _ (fun i _ => (hIntG i).const_mul _)
  have hh := integral_mono hIntProdG hIntSum hAM
  rw [integral_finset_sum _ (fun i _ => (hIntG i).const_mul _)] at hh
  simp only [integral_const_mul,hMeanG,mul_one,hw] at hh
  simp only [g,Finset.prod_div_distrib,integral_div] at hh
  exact (div_le_one (Finset.prod_pos (fun i _ => hap i))).mp hh

end KacLimitSet2611
