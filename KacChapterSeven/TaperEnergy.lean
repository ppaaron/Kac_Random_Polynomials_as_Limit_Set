import KacChapterSeven.GaussianTaper

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def endWeight (n : ℕ) (x : ℝ) (j : ℕ) := (1-(j:ℝ)/n)*x^j

theorem endWeight_lower {n j : ℕ} {A x : ℝ} (hn : 0 < n) (ha : 1 ≤ A)
    (hna : A ≤ n) (hx : x ∈ Icc (1-A/n) 1) (hj : (j:ℝ) < n/(2*A)) :
    1/4 ≤ endWeight n x j := by
  have hp : 0 < A := zero_lt_one.trans_le ha
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have ht := (lt_div_iff₀ (by positivity : 0 < 2*A)).mp hj
  have h₁ : 1/2 ≤ 1-(j:ℝ)/n := by
    have hv : (j:ℝ)/n ≤ 1/2 := (div_le_iff₀ hn').mpr (by
      linarith only [ht,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) j)])
    linarith
  have hx₀ : 0 ≤ x := by
    exact (sub_nonneg.mpr ((div_le_one hn').mpr hna)).trans hx.1
  have h₂ : 1/2 ≤ x^j := by
    have hv := one_add_mul_le_pow (by linarith : -2 ≤ x-1) j
    rw [show 1+(x-1) = x by ring] at hv
    have hu : (j:ℝ)*(A/n) ≤ 1/2 := by
      rw [← mul_div_assoc,div_le_iff₀ hn']
      linarith only [ht]
    linarith only [hv,hu,mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg (α:=ℝ) j)]
  exact le_trans (by norm_num : (1:ℝ)/4 ≤ (1/2)*(1/2))
    (mul_le_mul h₁ h₂ (by norm_num) (by linarith))

theorem endWeight_energy {n : ℕ} {A x : ℝ} (hn : 0 < n) (ha : 1 ≤ A)
    (hna : A ≤ n) (hx : x ∈ Icc (1-A/n) 1) :
    (Real.sqrt n/(8*A))^2 ≤ ∑ i : Fin n, endWeight n x i ^ 2 := by
  have hp : 0 < A := zero_lt_one.trans_le ha
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let N := ⌈(n:ℝ)/(2*A)⌉₊
  have hN : N ≤ n := Nat.ceil_le.mpr ((div_le_iff₀ (by positivity : 0 < 2*A)).mpr (by
    nlinarith))
  rw [Fin.sum_univ_eq_sum_range (fun i => endWeight n x i ^ 2)]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN)
    (fun _ _ _ => sq_nonneg _))
  calc
    _ ≤ (n/(2*A)) * ((1:ℝ)/4)^2 := by
      rw [div_pow,Real.sq_sqrt hn'.le]
      field_simp
      nlinarith
    _ ≤ (N:ℝ) * ((1:ℝ)/4)^2 := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (sq_nonneg _)
    _ = ∑ _ ∈ Finset.range N, ((1:ℝ)/4)^2 := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      exact pow_le_pow_left₀ (by norm_num) (endWeight_lower hn ha hna hx
        (Nat.lt_ceil.mp (Finset.mem_range.mp hi))) _

end KacChapterSeven
