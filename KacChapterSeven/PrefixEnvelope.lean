import KacChapterSeven.AbelDecay

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem row_width {w a v : ℝ} (hw : 1 ≤ w) (ha : 1 ≤ a) (hv : v ≤ w) (j : ℕ) :
    √((j:ℝ)+1)+√v ≤ √w*(2*a)*Real.exp (renorm w a j) := by
  have hw' := zero_lt_one.trans_le hw
  have ha' := zero_lt_one.trans_le ha
  have hx : √((j:ℝ)+1) ≤ √w*(1+(j:ℝ)/w) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hw'.le]
    have he : (j:ℝ)/w*w = j := div_mul_cancel₀ _ hw'.ne'
    linarith only [hw,he,Nat.cast_nonneg (α:=ℝ) j,
      mul_nonneg hw'.le (sq_nonneg ((j:ℝ)/w))]
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (renorm w a j)) ha'.le
  rw [renorm,add_mul,div_mul_cancel₀ _ ha'.ne',one_mul] at hh
  have hu := mul_le_mul_of_nonneg_left (show 1+(j:ℝ)/w+1 ≤ 2*a*Real.exp (renorm w a j) by
    unfold renorm; linarith only [hh,ha,show 0 ≤ (j:ℝ)/w by positivity]) (Real.sqrt_nonneg w)
  linarith only [hx,Real.sqrt_le_sqrt hv,hu]

variable {m b : Path} {L : ℝ} {M n k i r₀ r l : ℕ} {z : GapWorld}
  (h : ErrorSetup m b L M n k i r₀ r)

include h

theorem ErrorSetup.small_log :
    1+windowWidth M r L ≤ Real.exp (gapTrim n) := by
  rw [←Real.log_le_log_iff (by linarith only [h.width.1]) (Real.exp_pos _),Real.log_exp]
  linarith only [h.log_width,h.scale.trim,h.size.level]

theorem ErrorSetup.row_price :
    4*(1+windowWidth M r L)*(rowExponent 6 n+1) ≤ Real.exp (5*gapTrim n) := by
  have hh : 100 ≤ gapTrim n := by linarith only [h.trim,h.big]
  have ht : 12 ≤ Real.exp (gapTrim n) := by linarith only [hh,Real.add_one_le_exp (gapTrim n)]
  have hu : Real.log n ≤ Real.exp (gapTrim n) :=
    (Real.log_le_iff_le_exp (by linarith only [h.time])).mp (by linarith only [hh,h.late])
  have hr : rowExponent 6 n+1 ≤ Real.exp (2*gapTrim n) := by
    rw [rowExponent,two_mul,Real.exp_add]
    linarith only [hu,ht,mul_le_mul_of_nonneg_right ht (Real.exp_pos (gapTrim n)).le]
  refine (mul_le_mul (mul_le_mul (by linarith only [ht] : 4 ≤ Real.exp (gapTrim n))
    h.small_log (by linarith only [h.width.1]) (Real.exp_pos _).le) hr
    (by unfold rowExponent; linarith only [h.time]) (by positivity)).trans ?_
  rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  linarith only [hh]

theorem ErrorSetup.row_envelope (hz : GroupSample m b L n z) {σ : ℝ} (hs : |σ| = 1)
    {j : ℕ} (hj : j ≤ n) :
    |∑ l ∈ Finset.range (j+1), prefixTerms b σ (sampledTable L n z) (firstLayer k) l| ≤
      sd m b k*√(m i)*Real.exp (5*gapTrim n)*Real.exp (renorm (m i) (1+windowWidth M r L) j) := by
  have hw := row_width (by linarith [h.scales i] : 1 ≤ m i)
    (by linarith only [h.width.1] : 1 ≤ 1+windowWidth M r L)
    (sixty_mono h.par h.scale.large h.scale.index.1) j
  have hp : 0 < sd m b k := prefixSD_pos h.scales _ _
  refine (cluster_row_prefix hz.rows h.few hj hs).le.trans ?_
  unfold clusterRowSize
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hw hp.le) (by norm_num : (0:ℝ) ≤ 2))
      (by unfold rowExponent; linarith only [h.time] : 0 ≤ rowExponent 6 n+1)).trans ?_
  exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.row_price (by positivity : 0 ≤ sd m b k*√(m i)))
      (Real.exp_pos (renorm (m i) (1+windowWidth M r L) j)).le)

end KacChapterSeven
