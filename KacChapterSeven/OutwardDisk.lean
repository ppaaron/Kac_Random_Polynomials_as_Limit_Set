import KacChapterSeven.OutwardDensity
import KacChapterSeven.GrowingDisk

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def slowRadius (A : ℝ) := 1 - 5/A
def moderate (A : ℝ) (u : Path) (n : ℕ) := ∀ i ≤ n, |u i| ≤ A * ((i:ℝ)+1)^3

theorem weighted_disk_sum {n : ℕ} {A r : ℝ} {u : Path} (ha : 1 < A)
    (hu : moderate A u n) (hr : r ∈ Icc 0 (slowRadius A)) (s : Finset ℕ)
    (hs : ∀ i ∈ s, i ≤ n) : (∑ i ∈ s, ((i:ℝ)+1)*|u i| * r^i) ≤ A^6 := by
  let t := 1 - 1/A
  have hp := zero_lt_one.trans ha
  have h₁ : 0 ≤ t := sub_nonneg.mpr ((div_le_one hp).mpr ha.le)
  have h₂ : t < 1 := sub_lt_self _ (by positivity)
  have h₃ : r ≤ t^5 := by
    apply hr.2.trans
    have h := one_add_mul_le_pow (show -2 ≤ -(1/A) by
      linarith [(div_le_one hp).mpr ha.le]) 5
    norm_num only [Nat.cast_ofNat] at h
    rw [← sub_eq_add_neg] at h
    unfold slowRadius t
    convert h using 1
    ring
  have hsum (w : Finset ℕ) : (∑ i ∈ w, t^i) ≤ A := by
    have ht := hasSum_geometric_of_lt_one h₁ h₂
    refine (ht.summable.sum_le_tsum _ (fun _ _ => pow_nonneg h₁ _)).trans ?_
    rw [ht.tsum_eq]
    simp [t]
  have hterm (i : ℕ) (hi : i ∈ s) : ((i:ℝ)+1)*|u i| * r^i ≤ A^5*t^i := by
    have hbound : ((i:ℝ)+1)*t^i ≤ A := by
      have h := (Finset.sum_le_sum (s := Finset.range (i+1))
        (f := fun _ => t^i) (g := fun j => t^j) (fun j hj =>
          pow_le_pow_of_le_one h₁ h₂.le (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))).trans
          (hsum _)
      simpa using h
    calc
      _ ≤ ((i:ℝ)+1)*(A*((i:ℝ)+1)^3)*(t^5)^i := mul_le_mul
        (mul_le_mul_of_nonneg_left (hu _ (hs i hi)) (by positivity))
        (pow_le_pow_left₀ hr.1 h₃ i) (pow_nonneg hr.1 _) (by positivity)
      _ = A * (((i:ℝ)+1)*t^i)^4 * t^i := by rw [← pow_mul,mul_comm 5,pow_mul]; ring
      _ ≤ A * A^4 * t^i := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hbound 4) hp.le) (by positivity)
      _ = _ := by ring
  apply (Finset.sum_le_sum hterm).trans
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (hsum s) (by positivity : 0 ≤ A^5)).trans_eq (by ring)

theorem disk_upper {n : ℕ} {A : ℝ} {u : Path} (ha : 1 < A) (hu : moderate A u n)
    {z : ℂ} (hz : ‖z‖ ≤ slowRadius A) : ‖kacComplexEval u n z‖ ≤ A^6 := by
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (weighted_disk_sum ha hu ⟨norm_nonneg z,hz⟩ (Finset.range (n+1))
    (fun _ hi => Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (abs_nonneg _)
    (by simp)) (by positivity)

theorem disk_tail {K n : ℕ} {A y : ℝ} {u : Path} (ha : 1 < A) (hu : moderate A u n)
    (hy : y ∈ Icc 0 (slowRadius A)) (hk : A^8 ≤ (K:ℝ)) (hn : K ≤ n) :
    |kacEval u n y - kacEval u K y| ≤ 1/A := by
  have hp := zero_lt_one.trans ha
  have hs := Finset.range_mono (Nat.succ_le_succ hn)
  rw [kacEval,kacEval,← Finset.sum_sdiff_eq_sub hs]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_of_mul_le_mul_left _ (show 0 < A^8 by positivity)
  rw [Finset.mul_sum]
  have h := weighted_disk_sum ha hu hy (Finset.range (n+1) \ Finset.range (K+1))
    (fun _ hi => Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1))
  apply le_trans _ (h.trans (show A^6 ≤ A^8*(1/A) by
    rw [mul_one_div,le_div_iff₀ hp,← pow_succ]
    exact pow_le_pow_right₀ ha.le (by decide)))
  apply Finset.sum_le_sum
  intro i hi
  have hi' : (K:ℝ) ≤ (i:ℝ) := Nat.cast_le.mpr
    (Nat.le_of_succ_le (le_of_not_gt (mt Finset.mem_range.mpr (Finset.mem_sdiff.mp hi).2)))
  rw [abs_mul,abs_pow,abs_of_nonneg hy.1,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [hi',hk]) (abs_nonneg _)) (pow_nonneg hy.1 _)

end KacChapterSeven
