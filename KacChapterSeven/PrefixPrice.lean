import KacChapterSeven.KernelEnvelope

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 Polynomial

variable {P : ℝ[X]} {s W J R σ : ℝ} {d e : ℕ} {p : MarkIndex}
variable {m b : Path} {L : ℝ} {M n k i r₀ r l : ℕ} {z : GapWorld}
  (h : ErrorSetup m b L M n k i r₀ r)

include h

theorem ErrorSetup.prefix_price (a : LayerPolicy M r d e L J) :
    sd m b k*√(m i)*Real.exp (J+30*gapTrim n) ≤ |b i| := by
  have ht := h.scale.time
  unfold topTime at ht
  rw [Nat.cast_sub h.scale.index.1] at ht
  have ha : (i:ℝ)-firstLayer k ≥ gapTrim n/2 := by linarith only [ht,h.scale.hh]
  have hp : 0 < sd m b k := prefixSD_pos h.scales _ _
  have hv : ordinaryIndex k (firstLayer k) := ⟨le_rfl,Nat.le_add_right _ _⟩
  rw [h.scale.index.amplitude h.par h.scale.large,hv.ratio h.scale.index h.par h.scale.large,
    Real.sqrt_mul (h.positive _).le,←Real.exp_half]
  rw [←mul_assoc (sd m b k),mul_assoc (sd m b k * _),←Real.exp_add,
    ←Real.exp_add,mul_assoc (Real.exp _),mul_comm (Real.exp _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  have he : 0 ≤ (i:ℝ)-firstLayer k-110*Real.log r := by
    linarith only [ha,h.scale.trim,h.size.level]
  have hu := mul_le_mul_of_nonneg_right h.big he
  linarith only [hu,ha,a.wide,h.scale.trim,h.size.level,h.big]

theorem ErrorSetup.prefix_margin :
    2*(1+18*(1+windowWidth M r L)) ≤ Real.exp (15*gapTrim n) := by
  have ht : 100 ≤ gapTrim n := by linarith only [h.big,h.trim]
  have he : 40 ≤ Real.exp (14*gapTrim n) := by
    linarith only [ht,Real.add_one_le_exp (14*gapTrim n)]
  rw [show 15*gapTrim n = 14*gapTrim n+gapTrim n by ring,Real.exp_add]
  linarith only [h.small_log,h.width.1,mul_le_mul_of_nonneg_right he (Real.exp_pos (gapTrim n)).le]

theorem ErrorSetup.prefix_bound (a : LayerPolicy M r d e L J)
    (hk : KernelBound P L s W (windowWidth M r L) r e)
    (hs : s ∈ Icc (1/3) (3*groupLength M)) (hz : GroupSample m b L n z) (hσ : |σ| = 1) :
    PrefixBound m b L n k i z P σ s W J := by
  have hw := hk.nn
  have hp : 0 < sd m b k := prefixSD_pos h.scales _ _
  have he := abel_decay (by linarith only [h.scales i] : 1 ≤ m i)
    (by linarith only [h.width.1] : 1 ≤ 1+windowWidth M r L)
    (f:=fun j => kernelVal P L s (j/m i)) (n:=n)
    (A:=sd m b k*√(m i)*Real.exp (5*gapTrim n)) (B:=W*Real.exp (10*gapTrim n))
    (by positivity) (by positivity) (fun _ hj => h.row_envelope hz hσ hj)
    (h.kernel_envelope hk hs n).1 (fun j _ => (h.kernel_envelope hk hs j).2)
  unfold PrefixBound
  refine he.trans ?_
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),errorScale,Real.exp_neg,←div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _)]
  have hu := mul_le_mul_of_nonneg_left h.prefix_margin (show 0 ≤
    sd m b k*√(m i)*Real.exp (5*gapTrim n)*(W*Real.exp (10*gapTrim n))*Real.exp J by positivity)
  refine le_trans (le_trans (by ring_nf; exact le_rfl) hu) (le_trans ?_
    (mul_le_mul_of_nonneg_right (h.prefix_price a) hw))
  rw [show J+30*gapTrim n = 5*gapTrim n+10*gapTrim n+J+15*gapTrim n by ring,
    Real.exp_add,Real.exp_add,Real.exp_add]
  exact le_of_eq (by ring)

end KacChapterSeven
