import KacChapterSeven.LateBudget

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem scaled_error {w m a b : ℝ} {K n : ℕ} {X : Path} {z : Path × Path}
    (hk : 1 ≤ padScale K) (hX : Ambient K n m a b X) (hw : 0 < w)
    (hz : ∀ i, 0 < z.1 i) (hu : ∀ i, |z.2 i|=1) {i : ℕ} (hi : i ≤ n) :
    |X i - scaledMarks w m a (rawBackground a b X) z i| ≤
      |b-m| + 3*padScale K^4 * markAmplitude w (z.1 i) := by
  let Y := rawBackground a b X
  have ha : 1 ≤ a := hX.1
  have ha' := zero_lt_one.trans_le ha
  have hA : 1 ≤ padScale K^4 := one_le_pow₀ hk
  have hp := markAmplitude_pos hw (hz i)
  have h₁ : a*X i = Y i - b := by unfold Y rawBackground; ring
  unfold scaledMarks
  rw [←mul_div_cancel_left₀ (X i) ha'.ne',←sub_div,abs_div,abs_of_pos ha',h₁]
  apply (div_le_self (abs_nonneg _) ha).trans
  rw [restored,restoreOne]
  split_ifs with h
  · have hl : 1 ≤ markAmplitude w (z.1 i) :=
      one_le_pow₀ ((one_le_div (hz i)).mpr h)
    have he : |z.2 i * (markAmplitude w (z.1 i)-1)| = markAmplitude w (z.1 i)-1 := by
      rw [abs_mul,hu,one_mul,abs_of_nonneg (sub_nonneg.mpr hl)]
    have h₂ : |Y i| ≤ padScale K^4 := hX.2.2.2 i hi
    rw [show Y i-b-(z.2 i*(markAmplitude w (z.1 i)-1)-m) =
      Y i-(b-m)-z.2 i*(markAmplitude w (z.1 i)-1) by ring]
    apply (abs_sub _ _).trans
    rw [he]
    linarith only [abs_sub (Y i) (b-m),h₂,hl,hA,mul_le_mul_of_nonneg_left hl
      (zero_le_one.trans hA),mul_le_mul_of_nonneg_right hA hp.le]
  · rw [show Y i-b-(rawBackground a b X i-m) = -(b-m) by unfold Y; ring,abs_neg]
    exact le_add_of_nonneg_right (by positivity)

theorem scaled_size {w m a b : ℝ} {K n : ℕ} {X : Path} {z : Path × Path}
    (hk : 1 ≤ padScale K) (hX : Ambient K n m a b X) (hw : 0 < w)
    (hm : |m| ≤ padScale K^4) (hz : ∀ i, 0 < z.1 i) (hu : ∀ i, |z.2 i|=1)
    {i : ℕ} (hi : i ≤ n) :
    |scaledMarks w m a (rawBackground a b X) z i| ≤
      2*padScale K^4 + markAmplitude w (z.1 i) := by
  have ha := hX.1
  have hp := markAmplitude_pos hw (hz i)
  unfold scaledMarks restored restoreOne
  rw [abs_div,abs_of_pos (zero_lt_one.trans_le ha)]
  apply (div_le_self (abs_nonneg _) ha).trans
  apply (abs_sub _ _).trans
  split_ifs
  · rw [abs_mul,hu,one_mul]
    linarith only [abs_sub (markAmplitude w (z.1 i)) 1,abs_of_pos hp,
      abs_one (α:=ℝ),one_le_pow₀ (n:=4) hk,hm]
  · linarith only [hm,hX.2.2.2 i hi,hp]

theorem shift_budget :
    ∀ᶠ K in atTop, ∀ M : ℕ, M ≤ K → ∀ t : ℝ, t ≤ (K:ℝ)^(-(3/4):ℝ) →
      t*(∑ i ∈ Finset.range (M+1), 1 / Real.sqrt ((i:ℝ)+1)) ≤ padE K/2 := by
  filter_upwards [pad_small (by norm_num : -(1/4:ℝ)<0) (by norm_num : (0:ℝ)<1/2) 4 4,
    eventually_gt_atTop 0] with K h hk M hM t ht
  have hK : (0:ℝ) < K := by positivity
  have hA : 0 < padScale K := Real.exp_pos _
  have hl : Real.sqrt ↑(M+1:ℕ) ≤ 2*Real.sqrt K := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hK.le]
    exact_mod_cast (show M+1 ≤ 2^2*K by omega)
  have hh := (sum_range_inverse_sqrt_succ_le (M+1)).trans (mul_le_mul_of_nonneg_left hl
    (by norm_num))
  apply (mul_le_mul ht hh (by positivity) (by positivity)).trans
  rw [Real.sqrt_eq_rpow,show (K:ℝ)^(-(3/4):ℝ)*(2*(2*(K:ℝ)^(1/2:ℝ))) =
    4*((K:ℝ)^(-(3/4):ℝ)*(K:ℝ)^(1/2:ℝ)) by ring,←Real.rpow_add hK,
    show -(3/4:ℝ)+1/2 = -(1/4:ℝ) by norm_num,padE]
  field_simp
  linarith only [h]

end KacChapterSeven
