import KacChapterSeven.OrdinaryWeights

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem exponent_budget {L : ℝ} (hL : 1000 ≤ L) (i l j : ℕ) :
    (L-4.1)*((l:ℝ)-i) + (tailStart i l j:ℝ)*(-(0.99*L/((j:ℝ)+1))) ≤
      -(0.99*L) - 2*Nat.dist i l := by
  have hp : 0 < L := by linarith
  have hj : 0 < (j:ℝ)+1 := by positivity
  rcases lt_trichotomy l i with h|h|h
  · rw [tailStart,if_pos h,Nat.cast_zero,zero_mul,show Nat.dist i l = i-l by unfold Nat.dist; omega,
      Nat.cast_sub h.le]
    have hu : (l:ℝ)+1 ≤ i := by exact_mod_cast h
    nlinarith only [hL,hu,mul_nonneg (show 0 ≤ L-6.1 by linarith) (show 0 ≤ (i:ℝ)-l-1 by linarith)]
  · subst l
    simp only [tailStart,lt_self_iff_false,↓reduceIte,Nat.cast_add,Nat.cast_one,Nat.dist_self,
      Nat.cast_zero]
    field_simp
    linarith
  · rw [tailStart,if_neg h.not_gt,if_neg h.ne',Nat.cast_add,Nat.cast_one,
      show Nat.dist i l = l-i by unfold Nat.dist; omega,Nat.cast_sub h.le]
    have htail := Nat.lt_floor_add_one (collisionFactor (l-i-1)*((j:ℝ)+1))
    have h₁ := mul_le_mul_of_nonpos_right htail.le (neg_nonpos.mpr
      (show 0 ≤ 0.99*L/((j:ℝ)+1) by positivity))
    have hc : collisionFactor (l-i-1) = 1 + 1.021*((l:ℝ)-i) := by
      rw [collisionFactor,Nat.cast_sub (by omega : 1 ≤ l-i),Nat.cast_sub h.le,Nat.cast_one,
        sub_add_cancel]
    rw [hc,mul_assoc,mul_neg ((j:ℝ)+1),mul_div_cancel₀ _ hj.ne'] at h₁
    rw [hc]
    have hu : (i:ℝ) < l := by exact_mod_cast h
    linarith only [h₁,mul_pos hp (sub_pos.mpr hu),hu]

theorem mass_decay {L : ℝ} (hL : 1000 ≤ L) (i l j : ℕ) :
    Real.exp ((L-4.1)*((l:ℝ)-i)) * (radMark L j)^tailStart i l j * massBudget i l ≤
      Real.exp (-(0.99*L)) * (100000 * (1/2)^Nat.dist i l) := by
  rw [radMark,← Real.exp_nat_mul,← Real.exp_add]
  apply (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (exponent_budget hL i l j))
    (by unfold massBudget; positivity)).trans
  let d := Nat.dist i l
  have h : 4 ≤ Real.exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith only [Real.exp_one_gt_d9]
  have hl : (4:ℝ)^d ≤ Real.exp (2*d) := by
    rw [mul_comm,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h _
  rw [Real.exp_sub,div_mul_eq_mul_div,div_le_iff₀ (Real.exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤
    Real.exp (-(0.99*L)) * (100000 * (1/2)^d)))
  unfold massBudget d
  exact le_of_eq (by rw [mul_assoc, mul_assoc (100000:ℝ),← mul_pow]; norm_num)

theorem mark_geometric_budget {L a : ℝ} {j : ℕ} (hL : 10^12 ≤ L) (ha : 10^8 ≤ a)
    (hj : (j:ℝ)+1 ≤ 10000*a) :
    100000 / (a*(1-radMark L j)) ≤ 1/10 := by
  let x := 0.99*L/((j:ℝ)+1)
  have hp : 0 < L := by linarith
  have ha' : 0 < a := by linarith
  have hx : 0 < x := by unfold x; positivity
  have hh := (radMark_bounds hp j).2
  have hv : 1000000*(x+1) ≤ a*x := by
    have he : (1000000:ℝ) ≤ a/2 := by linarith
    have ht : 2000000 ≤ a*x := by
      unfold x
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      linarith only [hj,ha,mul_le_mul_of_nonneg_left hL ha'.le]
    linarith only [ht,mul_le_mul_of_nonneg_right he hx.le]
  have hy : x ≤ (1-radMark L j)*(x+1) := by
    have h := Real.add_one_le_exp x
    change x ≤ (1-Real.exp (-x))*(x+1)
    rw [Real.exp_neg,sub_mul,one_mul]
    have hm : (Real.exp x)⁻¹ * (x+1) ≤ 1 := by
      rw [inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
      exact h
    linarith
  rw [div_le_iff₀ (mul_pos ha' (sub_pos.mpr hh))]
  apply le_of_mul_le_mul_right _ (show 0 < x+1 by positivity)
  linarith only [hv,mul_le_mul_of_nonneg_left hy ha'.le]

end KacChapterSeven
