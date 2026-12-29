import KacChapterSeven.InwardCluster

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def radius (m b : ℕ → ℝ) (k : ℕ) := sd m b k / Real.sqrt (m (firstLayer k))
def expansion (L : ℝ) (k : ℕ) := Real.exp ((L+9)*width k)

theorem radius_nn (m b : ℕ → ℝ) (k : ℕ) : 0 ≤ radius m b k :=
  div_nonneg (sd_nn _ _ _) (Real.sqrt_nonneg _)

theorem variance_split {m : ℕ → ℝ} (hm : ∀ i, 2 ≤ m i) (b : ℕ → ℝ) (k : ℕ) :
    sd m b (k+1)^2 = sd m b k ^ 2 + ∑ i ∈ block k, V m b i := by
  rw [sd, sd, prefix_variance hm, prefix_variance hm, add_assoc, block,
    Finset.sum_range_add_sum_Ico _ (first_strict (Nat.lt_succ_self k)).le]

theorem factor_estimate {L : ℝ} (hL : 0 ≤ L) (k : ℕ) :
    1 + (width k+1) * (3 * boundFactor L k ^ 2) ≤ expansion L k ^ 2 := by
  have hw := width_ge k
  have he : 1 ≤ boundFactor L k := Real.one_le_exp (mul_nonneg (by linarith) (width_pos k).le)
  have haux : 1 + (width k+1)*3 ≤ Real.exp (6*width k) := by
    linarith [Real.add_one_le_exp (6*width k)]
  have hid : expansion L k ^ 2 = Real.exp (6*width k) * boundFactor L k ^ 2 := by
    rw [expansion, boundFactor, sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [hid]
  nlinarith only [mul_le_mul_of_nonneg_right haux (sq_nonneg (boundFactor L k)), one_le_pow₀ he (n := 2)]

variable {m b : ℕ → ℝ} {L : ℝ} (hp : InwardParameters L m b) (hL : 0 ≤ L)
include hp hL

theorem variance_upper_block (k i : ℕ) (hi : i ∈ block k) :
    V m b i ≤ 3 * (boundFactor L k ^ 2 * sd m b k ^ 2) := by
  have hm := all_scales hp hL
  have hr := hm (firstLayer k)
  refine (V_bounds hm b i).2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have he := pow_le_pow_left₀ (abs_nonneg _) (block_amplitude hp hL k i hi) 2
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by linarith)] at he
  rw [div_le_iff₀ (show 0 < m i by linarith [hm i])]
  exact he.trans (mul_le_mul_of_nonneg_left (block_min hp hL k i hi) (by positivity))

theorem sd_upper_step (k : ℕ) :
    sd m b (k+1) ≤ expansion L k * sd m b k := by
  have hh := Finset.sum_le_sum (s := block k) (fun i hi => variance_upper_block hp hL k i hi)
  rw [Finset.sum_const, nsmul_eq_mul, block_size] at hh
  have hsq : sd m b (k+1) ^ 2 ≤ (expansion L k * sd m b k)^2 := by
    rw [variance_split (all_scales hp hL), mul_pow]
    linarith only [hh,mul_le_mul_of_nonneg_right (factor_estimate hL k) (sq_nonneg (sd m b k))]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.exp_pos _).le (sd_nn _ _ _))

theorem sd_lower_step (k : ℕ) :
    sd m b k ^ 2 + 1 ≤ sd m b (k+1) ^ 2 := by
  have hm := all_scales hp hL
  have hr : 0 < m (firstLayer k) := lt_of_lt_of_le (by norm_num) (hm _)
  have hi : firstLayer k ∈ block k :=
    Finset.mem_Ico.mpr ⟨le_rfl, first_strict (Nat.lt_succ_self _)⟩
  rw [variance_split hm]
  apply add_le_add_right
  refine le_trans ?_ (Finset.single_le_sum (f := V m b) (fun j _ => variance_nonneg _ _) hi)
  refine le_trans ?_ (V_bounds hm b _).1
  have hfirst : b (firstLayer k) = Real.exp L * sd m b k * Real.sqrt (m (firstLayer k)) := by
    simpa only [Nat.add_zero,pow_zero, one_mul] using (hp.2 k).2.2.1 0 (Nat.succ_pos _)
  rw [hfirst, mul_pow, Real.sq_sqrt hr.le, mul_div_cancel_right₀ _ hr.ne']
  exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hL) (sd_large hm _ _))

theorem radius_step (k : ℕ) :
    radius m b (k+1) ≤ Real.exp ((9-L)*width k) * radius m b k := by
  have hm := all_scales hp hL
  have hr : 0 < m (firstLayer k) := lt_of_lt_of_le (by norm_num) (hm _)
  have he : Real.sqrt (m (firstLayer k)) * Real.exp (2*L*width k) ≤
      Real.sqrt (m (firstLayer (k+1))) := by
    have sqrt_exp (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x/2) := by
      conv_lhs => rw [show x = x/2+x/2 by ring, Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]
    rw [firstLayer,(hp.2 k).2.1,(hp.2 k).1 _ le_rfl, Real.sqrt_mul (by positivity), sqrt_exp]
    push_cast
    rw [show 4*L*((k:ℝ)+1)/2 = 2*L*width k by unfold width; ring]
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (le_mul_of_one_le_right hr.le (Real.one_le_exp (by positivity))))
      (Real.exp_pos _).le
  unfold radius
  refine (div_le_div₀ (mul_nonneg (Real.exp_pos _).le (sd_nn _ _ _))
    (sd_upper_step hp hL k) (by positivity) he).trans_eq ?_
  rw [show (L+9)*width k = (9-L)*width k + 2*L*width k by ring, Real.exp_add]
  field_simp

end KacChapterSeven
