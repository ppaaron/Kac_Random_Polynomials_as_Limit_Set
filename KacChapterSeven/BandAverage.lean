import KacChapterSeven.GapMean

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem sum_width (n : ℕ) :
    ∑ k ∈ Finset.range n, width k = (n:ℝ)*((n:ℝ)+1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,width]
    push_cast
    ring

theorem eventual_linear_sum {f : ℕ → ℝ} {D C d : ℝ} (hD : 0 < D) (hC : 0 ≤ C)
    (hd : d < D/2) (hf : ∀ k, 0 ≤ f k)
    (he : ∀ᶠ k in atTop, D*width k - C ≤ f k) :
    ∀ᶠ n : ℕ in atTop, d * (n:ℝ)^2 ≤ ∑ k ∈ Finset.range n, f k := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp he
  let B := C + D*width K
  have hl (k : ℕ) : D*width k-B ≤ f k := by
    unfold B
    rcases le_total K k with h|h
    · linarith only [hK k h,mul_pos hD (width_pos K)]
    · have hw : width k ≤ width K := by unfold width; gcongr
      linarith only [hf k,mul_le_mul_of_nonneg_left hw hD.le,hC]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (B/(D/2-d)))] with n hn
  apply le_trans _ (Finset.sum_le_sum (s := Finset.range n) (fun k _ => hl k))
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,sum_width,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul]
  have ht := (div_le_iff₀ (sub_pos.mpr hd)).mp hn
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n),
    mul_nonneg hD.le (Nat.cast_nonneg (α:=ℝ) n)]

theorem weighted_band_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {d D C : ℝ}
    (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X P)
    (hb : ∀ k w, X k w ∈ Icc (0:ℝ) (width k))
    (hD : 0 < D) (hC : 0 ≤ C) (hd : d < D/2)
    (he : ∀ᶠ k in atTop, D*width k-C ≤ ∫ w, X k w ∂P) :
    ∀ᵐ w ∂P, ∀ᶠ n : ℕ in atTop, d * (n:ℝ)^2 ≤ ∑ k ∈ Finset.range n, X k w := by
  obtain ⟨d',hd',hu⟩ := exists_between hd
  let E (n : ℕ) := {w | (∑ k ∈ Finset.range n, X k w) < d*(n:ℝ)^2}
  have hs : Summable (fun n => P.real (E n)) := by
    apply Summable.of_norm_bounded_eventually (Real.summable_exp_nat_mul_of_ge
      (show -((d'-d)^2/2) < 0 by have := sub_pos.mpr hd'; exact neg_neg_of_pos (by positivity))
      (f := fun n : ℕ => (n:ℝ)) fun _ => le_rfl)
    rw [Nat.cofinite_eq_atTop]
    have hsum := eventual_linear_sum hD hC hu
      (fun k => integral_nonneg (fun w => (hb k w).1)) he
    filter_upwards [hsum,eventually_gt_atTop 0] with n hn hp
    have hpos : 0 < (n:ℝ) := Nat.cast_pos.mpr hp
    have hb' (k : ℕ) (hk : k < n) (w : Ω) : X k w ∈ Icc (0:ℝ) (2*n) := by
      have hl : (k:ℝ)+1 ≤ n := by exact_mod_cast hk
      exact ⟨(hb k w).1,(hb k w).2.trans (show width k ≤ 2*n by unfold width; linarith)⟩
    have ht : 0 < (d'-d)*(n:ℝ)^2 := mul_pos (sub_pos.mpr hd') (by positivity)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    apply le_trans (bounded_sum_tail hm hi hb' (μ := d*(n:ℝ)^2) ht (by linarith only [hn]))
    apply le_of_eq
    congr 1
    field_simp
  filter_upwards [ae_eventually_notMem_of_summable_measureReal hs] with w hw
  exact hw.mono fun _ hn => le_of_not_gt hn

end KacChapterSeven
