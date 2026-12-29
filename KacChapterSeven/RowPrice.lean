import KacChapterSeven.DampedRow

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def rowDepth (n : ℕ) := ⌈4*Real.log n⌉₊

theorem row_depth {n : ℕ} (hn : 3 ≤ n) :
    1 ≤ Real.log n ∧ n+1 < 2^(rowDepth n) ∧ (rowDepth n:ℝ) ≤ 5*Real.log n := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  have ht : 1 ≤ Real.log n := (Real.le_log_iff_exp_le (by positivity)).mpr
    (by linarith [Real.exp_one_lt_d9])
  refine ⟨ht,?_,?_⟩
  · have hs : (n:ℝ)+1 < (n:ℝ)^2 := by nlinarith
    have hv : (n:ℝ)^2 ≤ 2^rowDepth n := by
      rw [←Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow,Nat.cast_ofNat]
      have hu : 4*Real.log n ≤ rowDepth n := Nat.le_ceil _
      linarith only [hu, mul_le_mul_of_nonneg_left
        (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
        (Nat.cast_nonneg (α:=ℝ) (rowDepth n))]
    exact_mod_cast hs.trans_le hv
  · have hu : (rowDepth n:ℝ) < 4*Real.log n+1 :=
      Nat.ceil_lt_add_one (by linarith)
    linarith

def rowConstant (L A : ℝ) :=
  5*11*4*2*(4*(A+6)+40)*Real.exp (decayPrice L)*Real.exp (L+1)

theorem rowConstant_pos (L : ℝ) {A : ℝ} (hA : 0 ≤ A) : 0 < rowConstant L A := by
  unfold rowConstant
  positivity

theorem row_price_bound {n d : ℕ} {A H : ℝ} (hn : 3 ≤ n) (hA : 0 ≤ A)
    (hH : 1 ≤ H) (hd : (d:ℝ) ≤ 2*H) (L : ℝ) :
    rowDepth n * rowPrice L A H n d ≤ rowConstant L A * H * (Real.log n)^2 * Real.exp (-H/2) := by
  obtain ⟨ht,_,hN⟩ := row_depth hn
  have hd' : 3+4*(d:ℝ) ≤ 11*H := by linarith only [hd,hH]
  have hr : rowFactor L A n ≤ (4*(A+6)+40)*Real.log n*Real.exp (L+1) := by
    unfold rowFactor rowExponent
    exact mul_le_mul_of_nonneg_right (by linarith only [ht]) (Real.exp_pos _).le
  have hD : 0 < rowDecay L H := by unfold rowDecay; positivity
  have hF := rowFactor_pos hn L hA
  unfold rowPrice
  apply le_trans (mul_le_mul hN
    (mul_le_mul (mul_le_mul_of_nonneg_right hd' hD.le)
      (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 2)) (by positivity) (by positivity))
    (by positivity) (by positivity))
  unfold rowConstant rowDecay
  rw [sub_eq_add_neg,Real.exp_add,neg_div]
  exact le_of_eq (by ring)

end KacChapterSeven
