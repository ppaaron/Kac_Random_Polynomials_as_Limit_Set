import KacChapterSeven.OutwardOffset

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def gapWeight (x r : ℝ) (n i : ℕ) := x^i * (1-r^(n-i))

theorem gapWeight_decreasing {x r : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hr : r ∈ Ioo (0:ℝ) 1)
    (n : ℕ) : Antitone (gapWeight x r n) := by
  intro i j hij
  exact mul_le_mul (pow_le_pow_of_le_one hx.1 hx.2 hij)
    (sub_le_sub_left (pow_le_pow_of_le_one hr.1.le hr.2.le (by omega : n-j ≤ n-i)) _)
    (sub_nonneg.mpr (pow_le_one₀ hr.1.le hr.2.le)) (pow_nonneg hx.1 _)

theorem gapWeight_lower {x r : ℝ} {m n : ℕ} (hx : x ∈ Icc (0:ℝ) 1)
    (hr : r ∈ Ioo (0:ℝ) 1) (hxm : (m:ℝ) * (1-x) ≤ 1/2) (hn : 2*m ≤ n) :
    m * (gapWeight x r n 0 / 4) ≤ ∑ i ∈ Finset.range (n+1), gapWeight x r n i := by
  have hh : 1/2 ≤ x^m := by
    have h := one_add_mul_le_pow (show -2 ≤ x-1 by linarith [hx.1]) m
    rw [show 1+(x-1) = x by ring] at h
    linarith only [h,hxm]
  have hr' : r^(n-m) * r^(n-m) ≤ r^n := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one hr.1.le hr.2.le (by omega)
  have hw : gapWeight x r n 0 / 4 ≤ gapWeight x r n m := by
    unfold gapWeight
    rw [pow_zero,one_mul,Nat.sub_zero]
    have h := mul_le_mul_of_nonneg_right hh
      (sub_nonneg.mpr (pow_le_one₀ hr.1.le hr.2.le (n := n-m)))
    nlinarith only [h,hr',sq_nonneg (1-r^(n-m))]
  rw [← nsmul_eq_mul]
  calc
    _ = ∑ _ ∈ Finset.range m, gapWeight x r n 0 / 4 := by simp
    _ ≤ ∑ i ∈ Finset.range m, gapWeight x r n i :=
      Finset.sum_le_sum (fun i hi => hw.trans
        (gapWeight_decreasing hx hr n (Finset.mem_range.mp hi).le))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega : m ≤ n+1)) (fun i _ _ =>
        mul_nonneg (pow_nonneg hx.1 _) (sub_nonneg.mpr (pow_le_one₀ hr.1.le hr.2.le)))

theorem abel_bound {w f : Path} {n : ℕ} {B : ℝ} (hw : Antitone w) (hz : w n = 0)
    (hf : ∀ j ≤ n, (∑ i ∈ Finset.range j, f i) ≤ B) :
    (∑ i ∈ Finset.range (n+1), w i * f i) ≤ w 0 * B := by
  have he := Finset.sum_range_by_parts w f (n+1)
  simp only [smul_eq_mul,Nat.add_sub_cancel,hz,zero_mul,zero_sub] at he
  have hstep (i : ℕ) (hi : i ∈ Finset.range n) :
      (w (i+1)-w i)*B ≤ (w (i+1)-w i)*(∑ j ∈ Finset.range (i+1), f j) :=
    mul_le_mul_of_nonpos_left (hf _ (Finset.mem_range.mp hi))
      (sub_nonpos.mpr (hw (Nat.le_succ _)))
  rw [he]
  apply (neg_le_neg (Finset.sum_le_sum hstep)).trans
  rw [← Finset.sum_mul,Finset.sum_range_sub,hz]
  simp

theorem two_root_identity {u : Path} {x y : ℝ} {n : ℕ}
    (hy : 0 < y) (hx0 : kacEval u n x = 0) (hy0 : kacEval u n y = 0) :
    (∑ i ∈ Finset.range (n+1), gapWeight x (x/y) n i * u i) = 0 := by
  calc
    _ = kacEval u n x - (x/y)^n * kacEval u n y := by
      rw [kacEval,kacEval,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have he : (x/y)^n = (x/y)^i * (x/y)^(n-i) := by
        rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
      rw [he,div_pow (x:ℝ) y i,gapWeight]
      have hh : y^i ≠ 0 := (pow_pos hy _).ne'
      field_simp
    _ = 0 := by rw [hx0,hy0]; ring

end KacChapterSeven
