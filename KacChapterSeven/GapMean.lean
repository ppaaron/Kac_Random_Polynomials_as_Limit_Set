import KacChapterSeven.GapTally

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem tally_mean {ν : Measure ℝ} [IsProbabilityMeasure ν] {S : Finset ℕ}
    {a d : ℝ} {t : Path} {J : ℕ}
    (h : ∀ j < J, d ≤ ∫ w, flips S (t j) (t (j+1)) a w ∂iidCoefficientMeasure ν) :
    Integrable (tally S a t J) (iidCoefficientMeasure ν) ∧
      J*d ≤ ∫ w, tally S a t J w ∂iidCoefficientMeasure ν := by
  have hi (j : ℕ) (_ : j ∈ Finset.range J) :
      Integrable (flips S (t j) (t (j+1)) a) (iidCoefficientMeasure ν) :=
    (integrable_const _).indicator (flipZone_meas _ _ _ _)
  refine ⟨integrable_finset_sum _ hi,?_⟩
  unfold tally
  rw [show (J:ℝ)*d = ∑ _i ∈ Finset.range J, d by simp,
    integral_finset_sum _ hi]
  exact Finset.sum_le_sum fun j hj => h j (Finset.mem_range.mp hj)

theorem both_mean {ν : Measure ℝ} [IsProbabilityMeasure ν] {S : Finset ℕ}
    {a h c p q : ℝ} {t : Path} {J : ℕ}
    (hp : 0 < p) (hs : ∀ j ≤ J, t j ∈ Icc p q) (ht : ∀ j, t (j+1) = t j + h)
    (hf : ∀ u : ℝ, |u| ∈ Icc p q → |u+h| ∈ Icc p q →
      c*h < (iidCoefficientMeasure ν).real (flipZone S u (u+h) a)) :
    2*(J*(c*h)) ≤ ∫ w, bothSides S a t J w ∂iidCoefficientMeasure ν := by
  have hpos (i : ℕ) (hi : i ≤ J) : |t i| ∈ Icc p q := by
    rw [abs_of_pos (hp.trans_le (hs _ hi).1)]
    exact hs _ hi
  have h₁ := tally_mean (ν := ν) (S := S) (a := a) (d := c*h) (t := t) (J := J) (by
    intro j hj
    rw [flips_mean,ht]
    exact (hf _ (hpos _ hj.le) (by rw [← ht]; exact hpos _ hj)).le)
  have h₂ := tally_mean (ν := ν) (S := S) (a := a) (d := c*h) (t := -t) (J := J) (by
    intro j hj
    rw [flips_symm,flips_mean,Pi.neg_apply,Pi.neg_apply]
    have he : -t (j+1) + h = -t j := by rw [ht]; ring
    have hu := hf (-t (j+1)) (by rw [abs_neg]; exact hpos _ hj)
      (by rw [he,abs_neg]; exact hpos _ hj.le)
    rw [he] at hu
    exact hu.le)
  unfold bothSides
  rw [two_mul,integral_add h₁.1 h₂.1]
  exact add_le_add h₁.2 h₂.2

theorem gapTally_mean {m b : Path} {L γ c : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hγ : 0 < γ) (hg : γ < L) (hc : 0 < c) (hc' : c < 1/π) :
    ∃ h > (0:ℝ), ∃ a > (0:ℝ), ∀ᶠ k in atTop,
      4*(L-γ)*c*width k - 2*c*h ≤ ∫ w, gapTally L γ h a m b k w ∂tableLaw m := by
  have hm := all_scales hp (by linarith)
  obtain ⟨h,hh,a,ha,δ,hδ,H⟩ := array_flips hc hc'
  refine ⟨h,hh,a,ha,?_⟩
  filter_upwards [gap_array_ready hp hL hγ hδ] with k hk
  letI := gapLaw_prob hm b k
  have hl : 0 < lowerSite L γ k := by
    unfold lowerSite
    have := gapStart_pos hL k
    have := width_pos k
    positivity
  have hf := both_mean (S := band L γ k) (J := slots L γ h k) (t := sites L γ h k)
    hl (fun _ hj => site_range hg hh hj) (sites_step L γ h k) (H _ _ _ _ _ hk)
  unfold gapTally
  refine le_trans ?_ (hf.trans_eq ((gapPath_preserving hm b k).hasLaw.integral_comp
    (both_meas _ _ _ _).aestronglyMeasurable).symm)
  have hs : 2*(L-γ)/h*width k < (slots L γ h k:ℝ)+1 := Nat.lt_floor_add_one _
  have ht := mul_le_mul_of_nonneg_right hs.le (by positivity : 0 ≤ 2*c*h)
  field_simp at ht
  linarith only [mul_le_mul_of_nonneg_left ht hc.le]

end KacChapterSeven
