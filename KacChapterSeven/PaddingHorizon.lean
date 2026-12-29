import KacChapterSeven.PaddingScale

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem log_le_pad :
    ∀ᶠ K in atTop, logHorizon (2*K) ≤ padScale K ^ 4 := by
  filter_upwards [eventually_ge_atTop 2,tendsto_log_natCast_atTop.eventually
    (eventually_ge_atTop 1),padScale_growth.eventually (eventually_ge_atTop 2)]
    with K hK h hA
  have ht : 1 ≤ Real.log K := h
  have h₁ : Real.log K ≤ padScale K ^ 2 := by
    let y := kacMainWindowStart 0.8 K
    have hy : 0 ≤ y := Real.rpow_nonneg (Real.log_natCast_nonneg _) _
    have hu : Real.log K ≤ y^2 := by
      unfold y kacMainWindowStart
      rw [sq,←Real.rpow_add (zero_lt_one.trans_le ht)]
      simpa using Real.rpow_le_rpow_of_exponent_le ht (by norm_num : (1:ℝ) ≤ 0.8+0.8)
    exact hu.trans (pow_le_pow_left₀ hy ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp y)) _)
  have h₂ : Real.log (↑(2*K:ℕ)) ≤ 2*Real.log K := by
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),ht]
  have h₃ : 4*padScale K^2 ≤ padScale K^4 := by
    rw [show 4=2+2 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hA]) (by positivity)
  exact (horizon_compare (by omega : 2 ≤ 2*K)).2.trans (by linarith only [h₂,h₁,h₃])

def padIndex (K : ℕ) := ⌈Real.exp (padScale K^4)⌉₊

theorem padIndex_growth : Tendsto padIndex atTop atTop :=
  tendsto_nat_ceil_atTop.comp (Real.tendsto_exp_atTop.comp
    ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp padScale_growth))

theorem pad_horizon :
    ∀ᶠ K in atTop, 2*K ≤ padIndex K ∧ padScale K ^ 4 ≤ logHorizon (padIndex K) ∧
      logHorizon (padIndex K) ≤ padScale K ^ 5 := by
  filter_upwards [log_le_pad,padScale_growth.eventually (eventually_ge_atTop 4)] with K h hA
  let A := padScale K
  let N := padIndex K
  have h₁ : Real.exp (A^4) ≤ N := Nat.le_ceil _
  have h₂ : (N:ℝ) < Real.exp (A^4)+1 := Nat.ceil_lt_add_one (by positivity)
  have h₃ : A^4 ≤ logHorizon N := by
    have hu := Real.log_le_log (Real.exp_pos _) (h₁.trans (by linarith : (N:ℝ) ≤ N+2))
    rwa [Real.log_exp] at hu
  refine ⟨?_,h₃,?_⟩
  · have hv := (Real.log_le_log_iff (by positivity : 0 < (↑(2*K:ℕ):ℝ)+2)
      (by positivity : 0 < (N:ℝ)+2)).mp (h.trans h₃)
    exact Nat.cast_le (α:=ℝ) |>.mp (le_of_add_le_add_right hv)
  · have hh : (N:ℝ)+2 ≤ Real.exp (A^4)*Real.exp 3 := by
      have hE := Real.add_one_le_exp (A^4)
      have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 3) (Real.exp_pos (A^4)).le
      linarith only [h₂,hE,ht,show 0 ≤ A^4 by positivity]
    have hv := Real.log_le_log (by positivity) hh
    rw [← Real.exp_add,Real.log_exp] at hv
    apply hv.trans
    change A^4+3 ≤ A^5
    rw [pow_succ]
    have hx : 4 ≤ A := hA
    nlinarith only [one_le_pow₀ (by linarith : 1 ≤ A) (n:=4),hx]

end KacChapterSeven
