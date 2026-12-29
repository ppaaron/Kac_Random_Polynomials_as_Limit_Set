import KacChapterSeven.GapHorizon
import KacLimitSet2611.GaussianPositivePressure

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem gapHorizon_negligible {L : ℝ} (hL : 30 ≤ L) :
    Tendsto (fun n : ℕ => (gapHorizon L n:ℝ) / Real.log n) atTop (𝓝 0) := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (gapHorizon_growth hL)
  have h := (gapHorizon_limit hL).mul (tendsto_inv_atTop_zero.comp ht)
  rw [mul_zero] at h
  apply h.congr
  intro n
  have := gapHorizon_positive L n
  simp only [Function.comp_apply]
  field_simp

theorem gap_sum_upper {L D : ℝ} (hL : 30 ≤ L) {f : ℕ → ℝ}
    (h : Tendsto (fun k => f k / width k) atTop (𝓝 D)) {d : ℝ} (hd : D*rho L < d) :
    ∀ᶠ n : ℕ in atTop, (∑ k ∈ Finset.range (gapHorizon L n), f k) / Real.log n < d := by
  have hr := (rho_bounds hL).1
  obtain ⟨b,hb,hb'⟩ := exists_between ((lt_div_iff₀ hr).mpr hd)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (h.eventually (ge_mem_nhds hb))
  let C := ∑ k ∈ Finset.range K, |f k-b*width k|
  have hc : 0 ≤ C := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hu (k : ℕ) : f k ≤ b*width k + C := by
    rcases lt_or_ge k K with hl|hl
    · have ht : |f k-b*width k| ≤ C :=
        Finset.single_le_sum (f:=fun j => |f j-b*width j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.mpr hl)
      linarith only [(abs_le.mp ht).2]
    · exact ((div_le_iff₀ (width_pos k)).mp (hK k hl)).trans (le_add_of_nonneg_right hc)
  have ht := ((gapHorizon_sum hL).const_mul b).add ((gapHorizon_negligible hL).mul_const C)
  rw [zero_mul,add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds ((lt_div_iff₀ hr).mp hb'))] with n hn
  apply lt_of_le_of_lt _ hn
  have hs := Finset.sum_le_sum (s:=Finset.range (gapHorizon L n)) (fun k _ => hu k)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  apply (div_le_div_of_nonneg_right hs (Real.log_natCast_nonneg n)).trans_eq
  rw [add_div,mul_div_assoc,mul_div_right_comm _ C]

theorem gap_sum_limit {L D : ℝ} (hL : 30 ≤ L) {f : ℕ → ℝ}
    (h : Tendsto (fun k => f k / width k) atTop (𝓝 D)) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (gapHorizon L n), f k) / Real.log n) atTop
      (𝓝 (D*rho L)) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => ?_,fun b hb => gap_sum_upper hL h hb⟩
  have hn : Tendsto (fun k => -f k / width k) atTop (𝓝 (-D)) := by
    simpa only [neg_div] using h.neg
  simpa only [Finset.sum_neg_distrib,neg_div,neg_lt_neg_iff] using
    gap_sum_upper hL (f:=fun k => -f k) hn (d:=-a) (by linarith)

def sectionPressure (L θ : ℝ) (k : ℕ) :=
  cgf (gaussianZeroCount (2*L*width k)) gaussianCoefficientMeasure θ

theorem gap_pressure_limit {L θ : ℝ} (hL : 30 ≤ L) (ht : 0 ≤ θ) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (gapHorizon L n), 2*sectionPressure L θ k) /
      Real.log n) atTop (𝓝 (gapShare L*kacPressure θ)) := by
  have hp : 0 < 2*L := by linarith
  have h := ((tendsto_gaussianZeroCount_cgf_positive θ ht).comp
    (width_growth.const_mul_atTop hp)).const_mul (4*L)
  have he : 4*L*kacPressure θ*rho L = gapShare L*kacPressure θ := by
    have : 0 < 4*L+4.1 := by linarith
    unfold gapShare rho
    field_simp
    ring
  rw [←he]
  apply gap_sum_limit hL
  apply h.congr
  intro k
  have hl := width_pos k
  have hL' : 0 < L := by linarith
  simp only [Function.comp_apply,sectionPressure]
  field_simp
  norm_num

end KacChapterSeven
