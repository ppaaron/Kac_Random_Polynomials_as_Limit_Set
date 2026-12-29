import KacChapterSeven.DecaySum

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def layerGap (m : Path) (i l : ℕ) := |Real.log (m l)-Real.log (m i)|

structure ErrorSetup (m b : Path) (L : ℝ) (M n k i r₀ r : ℕ) : Prop where
  par : InwardParameters L m b
  scale : GroupScale L n i k r
  size : WindowSize M r
  big : 10^6 ≤ L
  base : 3 ≤ r₀
  rank : r₀ ≤ r
  clusters : k < gapHorizon L n
  few : k ≤ n
  late : 100*Real.log (Real.log n) ≤ gapTrim n
  time : 3 ≤ Real.log n
  trim : L ≤ gapTrim n

def shortCoord (w Y : ℝ) (p : MarkIndex) := sitePosition w p/(1+Y)

variable {m b : Path} {L : ℝ} {M n k i r₀ r : ℕ}
  (h : ErrorSetup m b L M n k i r₀ r)

include h

theorem ErrorSetup.scales (l : ℕ) : 2 ≤ m l := all_scales h.par (by linarith [h.big]) l

theorem ErrorSetup.positive (l : ℕ) : 0 < m l := by linarith [h.scales l]

theorem ErrorSetup.amp : 0 < |b i| := h.scale.index.nonzero h.par h.scale.large

theorem ErrorSetup.width : 1 ≤ windowWidth M r L ∧ 2*windowWidth M r L ≤ (r:ℝ)^2 :=
  ⟨h.size.wide h.scale.large,(h.size.width h.scale.large).2⟩

theorem ErrorSetup.log_width : Real.log (1+windowWidth M r L) ≤ 2*Real.log r := by
  have hh := h.width
  have hr : (0:ℝ) < r := by linarith [h.size.r_ge]
  refine (Real.log_le_log (by linarith : 0 < 1+windowWidth M r L)
    (by linarith : 1+windowWidth M r L ≤ (r:ℝ)^2)).trans_eq ?_
  rw [Real.log_pow,Nat.cast_ofNat]

theorem ErrorSetup.space : (1+windowWidth M r L)*(2*Real.log n) ≤ Real.exp (gapTrim n) := by
  have ht : 0 < Real.log n := by linarith [h.time]
  have hy : 0 < 1+windowWidth M r L := by linarith [h.width.1]
  rw [←Real.log_le_log_iff (by positivity) (Real.exp_pos _),
    Real.log_mul hy.ne' (by positivity),Real.log_mul (by norm_num) ht.ne',Real.log_exp]
  linarith only [h.log_width,h.scale.trim,h.late,h.scale.log_base,Real.log_two_lt_d9]

theorem ErrorSetup.gap_le (l : ℕ) : 2*|(i:ℝ)-l| ≤ layerGap m i l := by
  unfold layerGap
  rcases le_total i l with ha|ha
  · have ht := leadDistance_growth h.par h.scale.large i 0 (l-i)
    unfold leadDistance at ht
    rw [Nat.add_sub_of_le ha,Nat.cast_sub ha] at ht
    rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr ha))]
    exact le_trans (by linarith only [ht]) (le_abs_self _)
  have ht := leadDistance_growth h.par h.scale.large l 0 (i-l)
  unfold leadDistance at ht
  rw [Nat.add_sub_of_le ha,Nat.cast_sub ha] at ht
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ha))]
  exact le_trans (by linarith only [ht]) (neg_le_abs _)

theorem ErrorSetup.near_gap {l : ℕ} (hl : ordinaryIndex k l) :
    Real.log (m l)-Real.log (m i) = 4.1*((l:ℝ)-i) := by
  rw [h.scale.index.ratio hl h.par h.scale.large,
    Real.log_mul (h.positive _).ne' (Real.exp_ne_zero _),Real.log_exp]
  ring

end KacChapterSeven
