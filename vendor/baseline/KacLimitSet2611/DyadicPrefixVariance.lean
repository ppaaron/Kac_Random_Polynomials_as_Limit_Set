import KacLimitSet2611.IndependentPrefixMaximal
import KacLimitSet2611.ChernoffUpper
import Mathlib.Data.Nat.Log

/-! A polynomial variance saving for complete blocks gives an almost-sure
power saving simultaneously over all coordinate horizons. -/
open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology

namespace KacLimitSet2611

theorem ae_eventually_prefix_le_of_polynomial_variance
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (h₂ : ∀ i, MemLp (X i) 2 μ)
    (hm : ∀ i, (∫ ω,X i ω ∂μ)=0) (hi : iIndepFun X μ)
    {J : ℕ → ℕ} (hJ : Monotone J) {κ A : ℝ} (hκ : 0<κ) (hκ₁ : κ≤1)
    (hVar : ∀ᶠ n : ℕ in atTop,
      (∑ i∈range (J n), ∫ ω,(X i ω)^2 ∂μ) ≤ A*(n:ℝ)^(1-κ)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      |∑ i∈range (J n),X i ω| ≤ 2*(n:ℝ)^(1/2-κ/4) := by
  let b (k : ℕ) := (2:ℕ)^k
  let q : ℝ := 1/2-κ/4
  have hq : 0≤q := by dsimp [q]; linarith
  have hq₁ : q≤1 := by dsimp [q]; linarith
  let E (k : ℕ) := {ω | ∃ j ≤ J (b k), (b k:ℝ)^q ≤ |∑ i∈range j,X i ω|}
  have hb : Tendsto b atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ))
  have hbpos (k : ℕ) : 0 < (b k:ℝ) := Nat.cast_pos.mpr (pow_pos (by decide : 0<(2:ℕ)) k)
  have hBound : ∀ᶠ k : ℕ in atTop, μ.real (E k) ≤ A*(b k:ℝ)^(-κ/2) := by
    filter_upwards [hb.eventually hVar] with k hk
    let x := (b k:ℝ)
    have hx : 0<x := hbpos k
    have hT := Real.rpow_pos_of_pos hx q
    have h := independent_centered_max_prefix_prob_le hX h₂ hm hi (J (b k)) hT
    refine h.trans ((div_le_div_of_nonneg_right hk (sq_nonneg _)).trans_eq ?_)
    change A*x^(1-κ)/(x^q)^2 = A*x^(-κ/2)
    rw [← Real.rpow_natCast,← Real.rpow_mul hx.le,mul_div_assoc,← Real.rpow_sub hx]
    congr 1
    congr 1
    dsimp [q]
    norm_num
    ring
  let r := (2:ℝ)^(-κ/2)
  have hr : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr₁ : r<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have he (k : ℕ) : (b k:ℝ)^(-κ/2)=r^k := by
    unfold b r
    rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast,← Real.rpow_mul (by norm_num : 0≤(2:ℝ))]
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : 0≤(2:ℝ))]
    congr 1
    ring
  obtain ⟨K,hK⟩ := eventually_atTop.mp hBound
  have hSum : Summable (fun k => μ.real (E k)) := by
    apply (summable_nat_add_iff K).mp
    refine (((summable_geometric_of_lt_one hr hr₁).mul_left A).comp_injective
      (show Function.Injective (fun k : ℕ => k+K) from fun _ _ h => Nat.add_right_cancel h)).of_nonneg_of_le
      (fun _ => measureReal_nonneg) ?_
    intro k
    have h := hK (k+K) (by omega)
    rwa [he] at h
  filter_upwards [ae_eventually_notMem_of_summable_measureReal hSum] with ω hω
  obtain ⟨M,hM⟩ := eventually_atTop.mp hω
  filter_upwards [eventually_ge_atTop (b M),eventually_ge_atTop (1:ℕ)] with n hn hn₁
  let k := Nat.log 2 n
  have hkM : M ≤ k := Nat.le_log_of_pow_le (by decide : 1<(2:ℕ)) hn
  have hlo : b k≤n := Nat.pow_log_le_self 2 (by omega)
  have hup : n≤b (k+1) := (Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)) n).le
  have hGood : |∑ i∈range (J n),X i ω| ≤ (b (k+1):ℝ)^q :=
    le_of_lt (lt_of_not_ge (fun hbad => hM (k+1) (by omega) ⟨J n,hJ hup,hbad⟩))
  refine hGood.trans ?_
  have hpow : (b (k+1):ℝ) ≤ 2*(n:ℝ) := by
    have hb' : (b k:ℝ) ≤ (n:ℝ) := Nat.cast_le.mpr hlo
    have h := mul_le_mul_of_nonneg_right hb'
      (show 0≤(2:ℝ) by norm_num)
    simpa only [b,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul,pow_succ,mul_comm (2:ℝ)] using h
  calc
    _ ≤ (2*(n:ℝ))^q := Real.rpow_le_rpow (by positivity) hpow hq
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) (Nat.cast_nonneg _)]
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hq₁
      rw [Real.rpow_one] at h
      exact mul_le_mul_of_nonneg_right h (by positivity)

end KacLimitSet2611

