import KacChapterSeven.MarkCoordinates

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def block (k : ℕ) := Finset.Ico (firstLayer k) (firstLayer (k+1))
def width (k : ℕ) : ℝ := (k:ℝ)+1
def sd (m b : ℕ → ℝ) (k : ℕ) := prefixSD m b (firstLayer k)
def boundFactor (L : ℝ) (k : ℕ) := Real.exp ((L+6)*width k)

theorem width_ge (k : ℕ) : 1 ≤ width k := by simp [width]
theorem width_pos (k : ℕ) : 0 < width k := zero_lt_one.trans_le (width_ge k)
theorem block_size (k : ℕ) : ((block k).card : ℝ) = width k + 1 := by
  rw [block, Nat.card_Ico, firstLayer, show firstLayer k+(k+1)+1-firstLayer k = k+1+1 by omega]
  simp [width]

theorem sd_nn (m b : ℕ → ℝ) (k : ℕ) : 0 ≤ sd m b k := Real.sqrt_nonneg _

theorem sd_large {m : ℕ → ℝ} (hm : ∀ i, 2 ≤ m i) (b : ℕ → ℝ) (k : ℕ) :
    1 ≤ sd m b k := by
  have he := prefix_variance hm b (firstLayer k)
  have hh : 0 ≤ ∑ i ∈ Finset.range (firstLayer k), V m b i :=
    Finset.sum_nonneg fun _ _ => variance_nonneg _ _
  change (sd m b k)^2 = _ at he
  nlinarith [sd_nn m b k]

variable {L : ℝ} {m b : ℕ → ℝ} (hp : InwardParameters L m b) (hL : 0 ≤ L)
include hp

theorem block_balance (k : ℕ) (hm : ∀ i, 2 ≤ m i) :
    ∑ i ∈ block k, b i / m i = 0 := by
  let t := firstLayer k + (k+1)
  have ht : 0 < m t := lt_of_lt_of_le (by norm_num) (hm t)
  have he := Finset.sum_range_add_sum_Ico (fun i => b i / m i)
    (show firstLayer k ≤ t by unfold t; omega)
  have he' := Finset.sum_range_add_sum_Ico (fun i => b i / m i) (first_strict (Nat.lt_succ_self k)).le
  rw [show firstLayer (k+1) = t+1 from rfl, Finset.sum_range_succ] at he'
  have hab : b t = -(m t) * ∑ i ∈ Finset.Ico (firstLayer k) t, b i / m i := (hp.2 k).2.2.2
  have hc : b t / m t = -(∑ i ∈ Finset.Ico (firstLayer k) t, b i / m i) := by
    rw [hab]; field_simp
  change ∑ i ∈ Finset.Ico (firstLayer k) (t+1), b i / m i = 0
  linarith only [he,he',hc]

include hL

theorem block_min (k i : ℕ) (hi : i ∈ block k) : m (firstLayer k) ≤ m i := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hi
  rw [firstLayer] at h₂
  have he := (hp.2 k).1 (i-firstLayer k) (by omega)
  rw [Nat.add_sub_of_le h₁] at he
  have h := base_scale hp hL k
  conv_rhs => rw [he]
  exact le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by positivity))

theorem ordinary_bound (k i : ℕ) (hi : i ∈ Finset.Ico (firstLayer k) (firstLayer k+(k+1))) :
    |b i| ≤ Real.exp (L*width k) * sd m b k * Real.sqrt (m (firstLayer k)) := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hi
  let j := i-firstLayer k
  have hj : j < k+1 := by unfold j; omega
  have he := (hp.2 k).2.2.1 j hj
  rw [show firstLayer k+j = i by unfold j; omega] at he
  change b i = (-Real.exp L)^j * Real.exp L * sd m b k * Real.sqrt (m (firstLayer k)) at he
  rw [he, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (sd_nn _ _ _), abs_of_nonneg (Real.sqrt_nonneg _), ← Real.exp_nat_mul,
    ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (sd_nn _ _ _)
  rw [Real.exp_le_exp, width]
  have h : (j:ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ hj
  nlinarith

theorem block_amplitude (k i : ℕ) (hi : i ∈ block k) :
    |b i| ≤ boundFactor L k * sd m b k * Real.sqrt (m (firstLayer k)) := by
  let r := firstLayer k
  let t := r+(k+1)
  let B := Real.exp (L*width k) * sd m b k * Real.sqrt (m r)
  have hr : 0 < m r := lt_of_lt_of_le (by norm_num) (base_scale hp hL k)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (Real.exp_pos _).le (sd_nn _ _ _)) (Real.sqrt_nonneg _)
  have hw := width_ge k
  have hh : |b i| ≤ Real.exp (6*width k) * B := by
    have hmem : r ≤ i ∧ i < t+1 := Finset.mem_Ico.mp hi
    by_cases he : i = t
    · subst i
      have ht : b t = -m t * ∑ j ∈ Finset.Ico r t, b j / m j := (hp.2 k).2.2.2
      have hmt : m t = m r * Real.exp (4.1 * width k) := by
        simpa only [width, Nat.cast_add, Nat.cast_one] using (hp.2 k).1 (k+1) le_rfl
      have hsum : |∑ j ∈ Finset.Ico r t, b j / m j| ≤ width k * (B/m r) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hcard : ((Finset.Ico r t).card:ℝ) = width k := by
          simp [t, width]
        conv_rhs => rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j ∈ block k := Finset.mem_Ico.mpr
          ⟨(Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2.trans (Nat.lt_succ_self t)⟩
        have hmj := block_min hp hL k j hj'
        rw [abs_div,abs_of_pos (hr.trans_le hmj)]
        exact div_le_div₀ hB (ordinary_bound hp hL k j hj) hr hmj
      rw [ht, abs_mul, abs_neg, abs_of_pos (hr.trans_le (block_min hp hL k t hi))]
      refine (mul_le_mul_of_nonneg_left hsum (hr.trans_le (block_min hp hL k t hi)).le).trans ?_
      rw [hmt, show m r * Real.exp (4.1*width k) * (width k * (B / m r)) =
        Real.exp (4.1*width k) * width k * B by field_simp]
      apply mul_le_mul_of_nonneg_right _ hB
      have hle : width k ≤ Real.exp (1.9 * width k) := by
        linarith [Real.add_one_le_exp (1.9 * width k)]
      refine (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith
    · have hj : i ∈ Finset.Ico r t := Finset.mem_Ico.mpr ⟨hmem.1,by omega⟩
      exact (ordinary_bound hp hL k i hj).trans (le_mul_of_one_le_left hB
        (Real.one_le_exp (by linarith)))
  rw [boundFactor, add_mul, add_comm (L * _), Real.exp_add]
  simpa only [B,r,mul_assoc] using hh

end KacChapterSeven
