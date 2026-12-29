import KacChapterSeven.PrefixResampling

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial KacLimitSet2611

def prefixValue (b : Path) (L : ℝ) (n T : ℕ) (σ w s : ℝ) (P : ℝ[X]) (z : GapWorld) :=
  groupEval w L (polyPath w P (samplePrefix b L n T σ z)) n s

theorem prefixValue_meas (b : Path) (L : ℝ) (n T : ℕ) (σ w s : ℝ) (P : ℝ[X]) :
    Measurable (prefixValue b L n T σ w s P) := by
  unfold prefixValue groupEval polyPath
  exact Finset.measurable_sum _ fun j _ => (measurable_const.mul
    ((measurable_pi_apply j).comp (samplePrefix_meas b L n T σ))).mul measurable_const

variable {m b : Path} {L : ℝ} {n T : ℕ} {i : ℕ × ℕ}

theorem prefixValue_change (hp : InwardParameters L m b) (hL : 30 ≤ L) (hh : 0 < gapTrim n)
    (hi : available m L (gapTrim n) n i) (ht : i.1 < T) (hj : i.2 ≤ n)
    {z : GapWorld} (hz : flagAt i z.2 = 1) (u σ w s : ℝ) (P : ℝ[X]) :
    prefixValue b L n T σ w s P (freshPair i z u) - prefixValue b L n T σ w s P z =
      P.eval (i.2/w) * (σ^i.2*(b i.1*(u-amplitudeAt i z.2))) * Real.exp (-L*s*(i.2/w)) := by
  unfold prefixValue groupEval polyPath
  rw [←Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem i.2
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
  · rw [←sub_mul,←mul_sub,samplePrefix_change hp hL hh hi ht hz,if_pos rfl]
  intro j _ he
  rw [←sub_mul,←mul_sub,samplePrefix_change hp hL hh hi ht hz,if_neg he,mul_zero,zero_mul]

theorem prefixValue_increment (hp : InwardParameters L m b) (hL : 30 ≤ L) (hh : 0 < gapTrim n)
    (hi : available m L (gapTrim n) n i) (ht : i.1 < T) (hj : i.2 ≤ n)
    {z : GapWorld} (hz : flagAt i z.2 = 1) (u v : ℝ) {σ : ℝ} (hσ : |σ| = 1)
    (w s : ℝ) (P : ℝ[X]) :
    |prefixValue b L n T σ w s P (freshPair i z u) -
      prefixValue b L n T σ w s P (freshPair i z v)| =
        |b i.1| * polyEnvelope P L s (i.2/w) * |u-v| := by
  rw [←sub_sub_sub_cancel_right _ _ (prefixValue b L n T σ w s P z),
    prefixValue_change hp hL hh hi ht hj hz,prefixValue_change hp hL hh hi ht hj hz,
    ←sub_mul,←mul_sub,←mul_sub,←mul_sub,sub_sub_sub_cancel_right]
  simp only [polyEnvelope,abs_mul,abs_pow,hσ,one_pow,abs_of_pos (Real.exp_pos _),
    neg_mul]
  ring

end KacChapterSeven
