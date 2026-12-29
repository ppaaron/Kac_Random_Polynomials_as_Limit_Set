import KacChapterSeven.ClusterWindow

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def firstMassScale (m : Path) (k : ℕ) := m (firstLayer k)

theorem cluster_gap {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L)
    (k : ℕ) :
    firstMassScale m k * Real.exp (width k) ≤ firstMassScale m (k+1) ∧
    firstMassScale m (k+1) ≤ firstMassScale m k * Real.exp (5*L*width k) := by
  unfold firstMassScale
  rw [cluster_time_eq hp,cluster_time_eq hp,cluster_time_next,Real.exp_add]
  constructor <;> apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le <;>
    apply Real.exp_le_exp.mpr <;>
    linarith only [width_ge k,mul_le_mul_of_nonneg_right hL (width_pos k).le]

theorem cluster_sd_growth {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L)
    (k : ℕ) : sd m b (k+3) ≤ Real.exp (12*L*width k) * sd m b k := by
  have h (j : ℕ) := sd_upper_step hp (by linarith) j
  have hg (j : ℕ) : 0 ≤ expansion L j := (Real.exp_pos _).le
  refine (h (k+2)).trans ((mul_le_mul_of_nonneg_left
    ((h (k+1)).trans (mul_le_mul_of_nonneg_left (h k) (hg _))) (hg _)).trans ?_)
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sd_nn _ _ _)
  unfold expansion
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  rw [show width (k+2) = width k + 2 by unfold width; push_cast; ring,
    show width (k+1) = width k + 1 by simp [width]]
  linarith only [width_ge k,mul_le_mul_of_nonneg_right hL (width_pos k).le,
    mul_le_mul_of_nonneg_left (width_ge k) (show 0 ≤ L by linarith)]

theorem cluster_window_size {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L)
    (k : ℕ) {K : ℕ} (h1 : firstMassScale m (k+1) ≤ K) (h2 : (K:ℝ) < firstMassScale m (k+2))
    (h : 100*logStep K ^ 2 ≤ Real.exp (width k)) :
    firstMassScale m k * (100 * logStep K ^ 2) ≤ K ∧
    (K:ℝ) * logStep K ^ 2 ≤ firstMassScale m (k+3) ∧
    √(K:ℝ) ≤ √(firstMassScale m k) * Real.exp (15*L*width k) := by
  have ha (i : ℕ) : 0 < firstMassScale m i := by
    unfold firstMassScale
    linarith [all_scales hp (by linarith) (firstLayer i)]
  have hg := cluster_gap hp hL
  refine ⟨(mul_le_mul_of_nonneg_left h (ha _).le).trans ((hg k).1.trans h1),?_,?_⟩
  · apply le_trans _ (hg (k+2)).1
    have he : Real.exp (width k) ≤ Real.exp (width (k+2)) := by
      apply Real.exp_le_exp.mpr
      unfold width
      push_cast
      linarith
    exact mul_le_mul h2.le (by linarith [sq_nonneg (logStep K)]) (sq_nonneg _) (ha _).le
  · have hupper : (K:ℝ) ≤ firstMassScale m k * Real.exp (15*L*width k) := by
      apply h2.le.trans
      apply (hg (k+1)).2.trans
      apply (mul_le_mul_of_nonneg_right (hg k).2 (Real.exp_pos _).le).trans
      rw [mul_assoc,← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (ha _).le
      apply Real.exp_le_exp.mpr
      rw [show width (k+1) = width k + 1 by simp [width]]
      linarith only [mul_le_mul_of_nonneg_left (width_ge k) (show 0 ≤ L by linarith)]
    apply (Real.sqrt_le_sqrt hupper).trans
    rw [Real.sqrt_mul (ha _).le]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    have hh := Real.one_le_exp (show 0 ≤ 15*L*width k by
      have hl : 0 ≤ L := by linarith
      exact mul_nonneg (by positivity) (width_pos _).le)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hh,by nlinarith⟩

end KacChapterSeven
