import KacLimitSet2611.ChernoffUpper
import Mathlib

/-! A logarithmic height floor makes a double exponential derivative
tail summable even after any fixed polynomial-size union. -/
open Filter MeasureTheory Set
open scoped Topology

namespace KacLimitSet2611

theorem summable_inverse_shifted_nat_square (k : ℕ) :
    Summable (fun n : ℕ => (((n:ℝ)+k)^2)⁻¹) := by
  have h := (summable_nat_add_iff k).mpr
    (Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ)< -1))
  have he (n : ℕ) : ((n:ℝ)+k)^(-2:ℝ) = (((n:ℝ)+k)^2)⁻¹ := by
    rw [show (-2:ℝ)= -(2:ℝ) by rfl,Real.rpow_neg (by positivity),Real.rpow_two]
  simpa only [Nat.cast_add,he] using h

theorem summable_poly_exp_exp_of_loglog_height
    {h : ℕ → ℕ} {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (k : ℕ)
    (hh : ∀ᶠ n : ℕ in atTop, 8*Real.log (Real.log ((n:ℝ)+3))≤(h n:ℝ)) :
    Summable (fun n : ℕ => C*(((n:ℝ)+3)^k)*Real.exp (-c*Real.exp ((h n:ℝ)/4))) := by
  have hlog : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+3)) atTop atTop := by
    have he := (tendsto_atTop_add_const_right _ (3:ℝ) tendsto_natCast_atTop_atTop)
    exact Real.tendsto_log_atTop.comp he
  apply ((summable_inverse_shifted_nat_square 3).mul_left C).of_norm_bounded_eventually_nat
  filter_upwards [hh,hlog.eventually (eventually_ge_atTop (((k:ℝ)+2)/c))] with n hn hLn
  let N := (n:ℝ)+3
  let L := Real.log N
  have hN : 0 < N := by unfold N; positivity
  have hL : 0 < L := Real.log_pos (by unfold N; have h := Nat.cast_nonneg (α:=ℝ) n; linarith)
  have hE : L^2≤Real.exp ((h n:ℝ)/4) := by
    rw [←Real.exp_log hL,←Real.exp_nat_mul,show ((2:ℕ):ℝ)=2 by norm_num]
    apply Real.exp_le_exp.mpr
    exact (by linarith only [hn] : 2*Real.log L≤(h n:ℝ)/4)
  have hM : (k:ℝ)+2≤c*L := by
    have h := (div_le_iff₀ hc).mp hLn
    simpa only [mul_comm] using h
  have hP : N^k*Real.exp (-c*Real.exp ((h n:ℝ)/4))≤(N^2)⁻¹ := by
    have h₁ := mul_le_mul_of_nonneg_right hM hL.le
    have h₂ := mul_le_mul_of_nonneg_left hE hc.le
    rw [←Real.exp_log hN,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_nat_mul,←Real.exp_neg]
    apply Real.exp_le_exp.mpr
    change (k:ℝ)*L + -c*Real.exp ((h n:ℝ)/4) ≤ -((2:ℝ)*L)
    nlinarith only [h₁,h₂]
  change ‖C*N^k*Real.exp (-c*Real.exp ((h n:ℝ)/4))‖≤C*(N^2)⁻¹
  rw [Real.norm_of_nonneg (by positivity)]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hP hC

theorem ae_tendsto_zero_of_summable_count_thresholds
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ n ω,0≤X n ω)
    (h : ∀ k : ℕ, Summable (fun n => μ.real {ω | 1/((k:ℝ)+1) ≤ X n ω})) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 0) := by
  have he : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, X n ω < 1/((k:ℝ)+1) := by
    rw [ae_all_iff]
    intro k
    filter_upwards [ae_eventually_notMem_of_summable_measureReal (h k)] with ω hω
    filter_upwards [hω] with n hn
    exact lt_of_not_ge hn
  filter_upwards [he] with ω hω
  apply tendsto_order.2
  constructor
  · intro y hy
    exact Eventually.of_forall (fun n => hy.trans_le (hX n ω))
  · intro y hy
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hy
    filter_upwards [hω k] with n hn
    exact hn.trans hk

end KacLimitSet2611

