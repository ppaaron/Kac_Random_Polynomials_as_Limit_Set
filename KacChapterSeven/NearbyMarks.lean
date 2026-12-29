import KacChapterSeven.NearbyScale

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

variable {L : ℝ} {n i k r l j : ℕ} {m b : Path}

theorem ordinaryIndex.amplitude (hi : ordinaryIndex k i) (hp : InwardParameters L m b)
    (hL : 30 ≤ L) : |b i| = Real.exp (L*((i:ℝ)-firstLayer k)) *
      Real.exp L * sd m b k * Real.sqrt (m (firstLayer k)) := by
  have hm := all_scales hp (by linarith)
  have hh := (hp.2 k).2.2.1 (i-firstLayer k) (by have := hi.2; have := hi.1; omega)
  rw [Nat.add_sub_of_le hi.1] at hh
  have hu : 0 < prefixSD m b (firstLayer k) := prefixSD_pos hm b _
  rw [hh,←Nat.cast_sub hi.1,mul_comm L,Real.exp_nat_mul]
  simp only [abs_mul,abs_pow,abs_neg,abs_of_pos (Real.exp_pos _),abs_of_pos hu,
    abs_of_nonneg (Real.sqrt_nonneg _),sd]

theorem ordinaryIndex.amp_ratio (hi : ordinaryIndex k i) (hl : ordinaryIndex k l)
    (hp : InwardParameters L m b) (hL : 30 ≤ L) :
    |b l| = |b i| * Real.exp (L*((l:ℝ)-i)) := by
  rw [hl.amplitude hp hL,hi.amplitude hp hL,show L*((l:ℝ)-firstLayer k) =
    L*((i:ℝ)-firstLayer k)+L*((l:ℝ)-i) by ring,Real.exp_add]
  ring

theorem GroupScale.available (g : GroupScale L n i k r) (hp : InwardParameters L m b)
    (hl : firstLayer k ≤ l) (hj : (j:ℝ) ≤ m i*Real.exp (gapTrim n)) :
    available m L (gapTrim n) n (l,j) := by
  refine or_iff_not_imp_left.mpr ?_
  intro hs
  obtain ⟨a,ha⟩ := not_not.mp hs
  have hh := g.hh
  have ht : a < k := by
    by_contra! h
    have hu : m (firstLayer k+(k+1)) ≤ m (firstLayer a+(a+1)) :=
      sixty_mono hp g.large (Nat.add_le_add (first_strict.monotone h) (Nat.succ_le_succ h))
    rw [gap_scale hp,gap_scale hp,Real.exp_le_exp] at hu
    have hm : 2 ≤ m i := all_scales hp (by linarith [g.large]) i
    have hi : 0 < m i := by linarith
    have hz : 1 ≤ m i*Real.exp (gapTrim n) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp_iff.mpr (by linarith))
    have h₁ := Real.log_le_log (by positivity : 0 < (j:ℝ)+1)
      (show (j:ℝ)+1 ≤ m i*Real.exp (gapTrim n)*Real.exp 1 by
        nlinarith only [hj,hz,mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (by positivity : 0 ≤ m i*Real.exp (gapTrim n))])
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),Real.log_mul hi.ne'
      (Real.exp_ne_zero _),Real.log_exp,Real.log_exp] at h₁
    linarith only [ha.2.1,g.ends.trans (min_le_left _ _),g.index.time hp,hu,h₁,hh]
  have hv := sixty_mono hp g.large ((first_strict.monotone (Nat.succ_le_of_lt ht)).trans hl)
  rw [cluster_time_eq hp] at hv
  have hw := Real.log_le_log (Real.exp_pos _) hv
  rw [Real.log_exp] at hw
  change Real.log ((j:ℝ)+1) < Real.log (m l)
  linarith only [hw,ha.2.2.trans (min_le_left _ _),hh]

end KacChapterSeven
