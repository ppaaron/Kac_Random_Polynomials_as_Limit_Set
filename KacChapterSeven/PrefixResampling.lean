import KacChapterSeven.PrefixSample

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial KacLimitSet2611

def amplitudeAt (i : ℕ × ℕ) (w : MarkTable) := (tableEntry i w).2

variable {m b : Path} {L : ℝ} {n T : ℕ} {i : ℕ × ℕ}

theorem splice_fresh_mark (hp : InwardParameters L m b) (hL : 30 ≤ L) (hh : 0 < gapTrim n)
    (hi : available m L (gapTrim n) n i) {z : GapWorld} (hz : flagAt i z.2 = 1)
    (u : ℝ) (j k : ℕ) :
    Z b k (gapSplice L (gapTrim n) n (freshPair i z u) j).2 -
      Z b k (gapSplice L (gapTrim n) n z j).2 =
      if (k,j) = i then b i.1*(u-amplitudeAt i z.2) else 0 := by
  by_cases he : (k,j) = i
  · subst i
    rw [if_pos rfl]
    let p := (k,j)
    have hv (w : GapWorld) : Z b k (gapSplice L (gapTrim n) n w j).2 =
        b k*flagAt p w.2*amplitudeAt p w.2 :=
      congrArg (marked (b k)) (splice_available hp hL hh w hi)
    have hu : amplitudeAt p (freshPair p z u).2 = u := (fresh_pair_mark p p z u).trans (if_pos rfl)
    rw [hv,hv,fresh_pair_flag,hu,hz,mul_one]
    change b k * u - b k * amplitudeAt p z.2 = b k * (u-amplitudeAt p z.2)
    ring
  have hx := congrArg (marked (b k)) (splice_fresh_other L (gapTrim n) n he z u)
  rw [if_neg he]
  exact sub_eq_zero.mpr hx

theorem samplePrefix_change (hp : InwardParameters L m b) (hL : 30 ≤ L) (hh : 0 < gapTrim n)
    (hi : available m L (gapTrim n) n i) (ht : i.1 < T)
    {z : GapWorld} (hz : flagAt i z.2 = 1) (u σ : ℝ) (j : ℕ) :
    samplePrefix b L n T σ (freshPair i z u) j - samplePrefix b L n T σ z j =
      if j = i.2 then σ^j*(b i.1*(u-amplitudeAt i z.2)) else 0 := by
  unfold samplePrefix truncatedCoeff
  rw [←mul_sub,splice_fresh_base,add_sub_add_left_eq_sub,←Finset.sum_sub_distrib]
  simp_rw [splice_fresh_mark hp hL hh hi hz]
  rcases i with ⟨a,d⟩
  by_cases he : j = d
  · subst j; simp [ht]
  simp [Prod.ext_iff,he]

end KacChapterSeven
