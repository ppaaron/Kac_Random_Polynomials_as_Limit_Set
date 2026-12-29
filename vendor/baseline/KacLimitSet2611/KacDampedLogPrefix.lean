import KacLimitSet2611.KacAbelDerivative

/-! Geometric damping converts a logarithmic prefix bound into a uniform
prefix bound at the scale set by the damping parameter. -/
open Set
open scoped BigOperators

namespace KacLimitSet2611

private theorem sub_mul_sum_pow (r : ℝ) (n : ℕ) :
    (1-r)*(∑ j ∈ Finset.range n,r^j)=1-r^n := by
  rw [←neg_sub r 1,neg_mul,mul_comm (r-1),geom_sum_mul,neg_sub]

private theorem sub_mul_sum_succ_pow (r : ℝ) (n : ℕ) :
    (1-r)*(∑ j ∈ Finset.range n,((j:ℝ)+1)*r^j) =
      (∑ j ∈ Finset.range n,r^j)-(n:ℝ)*r^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,mul_add,ih,Nat.cast_succ,pow_succ]
    ring

theorem abs_geometrically_damped_prefix_le_of_logarithmic
    {ξ : ℕ → ℝ} {n : ℕ} {C r : ℝ} (hC : 0 ≤ C) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hlog : ∀ k ≤ n, |∑ j ∈ Finset.range k,ξ j| ≤ C*Real.log ((k:ℝ)+1)) :
    |∑ j ∈ Finset.range n,r^j*ξ j| ≤ C*(Real.log ((1-r)⁻¹)+2) := by
  let s := 1-r
  let L := Real.log (s⁻¹)
  let S (k : ℕ) := ∑ j ∈ Finset.range k,ξ j
  have hs : 0 < s := sub_pos.mpr hr₁
  have hs₁ : s ≤ 1 := by unfold s; linarith only [hr₀]
  have hL : 0 ≤ L := Real.log_nonneg ((one_le_inv₀ hs).mpr hs₁)
  have hS (k : ℕ) (hk : k ≤ n) : |S k| ≤ C*(L+s*k) := by
    refine (hlog k hk).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have hk₀ : 0 < (k:ℝ)+1 := by positivity
    have h := Real.log_le_sub_one_of_pos (mul_pos hs hk₀)
    rw [Real.log_mul hs.ne' hk₀.ne'] at h
    unfold L
    rw [Real.log_inv]
    linarith only [h,hs₁,show s*((k:ℝ)+1)=s*k+s by ring]
  cases n with
  | zero =>
    rw [Finset.sum_range_zero,abs_zero]
    exact mul_nonneg hC (by linarith only [hL])
  | succ n =>
    have hterm : ((n:ℝ)+1)*r^n ≤ ∑ j ∈ Finset.range (n+1),r^j := by
      calc
        _ = ∑ _ ∈ Finset.range (n+1),r^n := by
          simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
        _ ≤ _ := Finset.sum_le_sum (fun j hj => pow_le_pow_of_le_one hr₀ hr₁.le
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    have hend : s*(((n:ℝ)+1)*r^n) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left hterm hs.le).trans ?_
      dsimp only [s]
      rw [sub_mul_sum_pow]
      exact sub_le_self _ (pow_nonneg hr₀ _)
    have hsum : s^2*(∑ j ∈ Finset.range n,((j:ℝ)+1)*r^j) ≤ 1 := by
      rw [sq,mul_assoc]
      change (1-r)*((1-r)*(∑ j ∈ Finset.range n,((j:ℝ)+1)*r^j)) ≤ 1
      rw [sub_mul_sum_succ_pow,mul_sub,sub_mul_sum_pow]
      nlinarith only [pow_nonneg hr₀ n,mul_nonneg hs.le
        (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (pow_nonneg hr₀ n))]
    have hgeom : s*(∑ j ∈ Finset.range n,r^j)=1-r^n := sub_mul_sum_pow r n
    have hsum' : |∑ j ∈ Finset.range n,r^j*S (j+1)| ≤
        ∑ j ∈ Finset.range n,r^j*(C*(L+s*(j+1:ℕ))) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul,abs_of_nonneg (pow_nonneg hr₀ _)]
      exact mul_le_mul_of_nonneg_left (hS _ (Nat.succ_le_succ (Finset.mem_range.mp hj).le))
        (pow_nonneg hr₀ _)
    have hsum_eq : (∑ j ∈ Finset.range n,r^j*(C*(L+s*(j+1:ℕ)))) =
        C*(L*(∑ j ∈ Finset.range n,r^j)+s*(∑ j ∈ Finset.range n,((j:ℝ)+1)*r^j)) := by
      simp only [Finset.mul_sum,←Finset.sum_add_distrib,Nat.cast_add,Nat.cast_one]
      apply Finset.sum_congr rfl
      intro j _
      ring
    change |∑ j ∈ Finset.range (n+1),r^j*ξ j| ≤ _
    simp only [mul_comm (r^_) (ξ _)]
    change |kacEval ξ n r| ≤ _
    rw [kacEval_abel_eq]
    change |r^n*S (n+1)+s*(∑ j ∈ Finset.range n,r^j*S (j+1))| ≤ _
    calc
      _ ≤ r^n*|S (n+1)|+s*|∑ j ∈ Finset.range n,r^j*S (j+1)| := by
        simpa only [abs_mul,abs_of_nonneg (pow_nonneg hr₀ n),abs_of_pos hs] using
          abs_add_le (r^n*S (n+1)) (s*(∑ j ∈ Finset.range n,r^j*S (j+1)))
      _ ≤ r^n*(C*(L+s*((n:ℝ)+1))) +
          s*(C*(L*(∑ j ∈ Finset.range n,r^j)+s*(∑ j ∈ Finset.range n,((j:ℝ)+1)*r^j))) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_add,Nat.cast_one] using (hS (n+1) (Nat.le_refl _))) (pow_nonneg hr₀ n)
        · exact mul_le_mul_of_nonneg_left (hsum'.trans_eq hsum_eq) hs.le
      _ = C*(L*(r^n+s*(∑ j ∈ Finset.range n,r^j))+
          s*(((n:ℝ)+1)*r^n)+s^2*(∑ j ∈ Finset.range n,((j:ℝ)+1)*r^j)) := by ring
      _ ≤ _ := by
        rw [hgeom]
        apply mul_le_mul_of_nonneg_left _ hC
        linarith only [hend,hsum,show L*(r^n+(1-r^n))=L by ring]

end KacLimitSet2611
