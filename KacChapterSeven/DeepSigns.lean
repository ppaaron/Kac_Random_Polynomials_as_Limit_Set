import KacChapterSeven.DeepMain

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem sign_preserved {x a c : ℝ} (h : |x-a*c| < |a| * c) : 0 < a*x := by
  rw [abs_lt] at h
  rcases le_total 0 a with hp|hn
  · rw [abs_of_nonneg hp] at h
    exact mul_pos (lt_of_le_of_ne hp (by intro e; subst a; linarith only [h.1,h.2]))
      (by linarith only [h.1])
  · rw [abs_of_nonpos hn] at h
    exact mul_pos_of_neg_of_neg (lt_of_le_of_ne hn (by intro e; subst a; linarith only [h.1,h.2]))
      (by linarith only [h.2])

theorem radMark_power {L : ℝ} (hL : 0 < L) (j : ℕ) :
    Real.exp (-(0.99*L)) ≤ radMark L j ^ j := by
  have hy := radMark_bounds hL j
  have h : radMark L j ^ (j+1) = Real.exp (-(0.99*L)) := by
    rw [radMark,← Real.exp_nat_mul,Nat.cast_add,Nat.cast_one,mul_neg,
      mul_div_cancel₀ _ (by positivity : (j:ℝ)+1 ≠ 0)]
  exact h.ge.trans (pow_le_pow_of_le_one hy.1.le hy.2.le (Nat.le_succ _))

theorem marked_signs {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 10^12 ≤ L) :
    ∀ᵐ w ∂tableLaw m, ∀ᶠ k in atTop, ∀ i ∈ deep k, byLayer w ∈ ordinaryGood L m i →
      ∀ n : ℕ, 10000 * m i ≤ n →
      PreservesSign (kacPolynomial (byDegree b w) n) b (markSample L (byLayer w)) (byLayer w) i := by
  have hm := all_scales hp (by linarith)
  have hl : 0 < L := by linarith
  filter_upwards [marked_approximation hp hL,
    (byLayer_preserving hm).quasiMeasurePreserving.ae (validMarks_ae hm)] with w hw hv
  filter_upwards [hw] with k hk
  intro i hi hg n hn
  let j := firstIndex (byLayer w i)
  let y := markSample L (byLayer w) i
  let c := (byLayer w i j).2 * y^j
  have hy : 0 < y := (radMark_bounds hl j).1
  have hu : 1 ≤ (byLayer w i j).2 := (hv i j).2.1
  have hc : Real.exp (-(0.99*L)) ≤ c :=
    (radMark_power hl j).trans (le_mul_of_one_le_left (by positivity) hu)
  have hj : byLayer w i ∈ firstHit j := (position_info hg.1).1
  have hsmall : 0.6 * layerLevel L b i < |b i| * c := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hc (abs_nonneg (b i)))
    change 0.6 * layerLevel L b i < layerLevel L b i
    linarith only [deep_positive hp hL hi]
  refine ⟨j,hj,?_,?_⟩
  · rw [kacPolynomial_eval]
    have he : firstContribution b (byLayer w) i y = b i*c := by
      change b i*(byLayer w i j).1*(byLayer w i j).2*y^j = _
      rw [hj.2]
      unfold c
      ring
    apply sign_preserved (c := c)
    rw [← he]
    exact (hk i hi hg n hn y (abs_of_pos hy)).trans_lt hsmall
  · rw [kacPolynomial_eval]
    have he : firstContribution b (byLayer w) i (-y) = (-1:ℝ)^j * b i * c := by
      change b i*(byLayer w i j).1*(byLayer w i j).2*(-y)^j = _
      rw [hj.2,neg_pow]
      unfold c
      ring
    apply sign_preserved (c := c)
    rw [← he,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact (hk i hi hg n hn (-y) (by rw [abs_neg,abs_of_pos hy])).trans_lt hsmall

end KacChapterSeven
