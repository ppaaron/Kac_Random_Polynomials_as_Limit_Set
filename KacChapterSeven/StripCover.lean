import KacChapterSeven.StripEnvelope

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet Metric

theorem strip_cover {n : ℕ} {u : Path} {A : ℝ} (hn : 0 < n) (ha : 3 ≤ A)
    (he : Real.exp 4 ≤ A) (hna : A ≤ n)
    (hpartial : ∀ j ≤ n+1, |∑ i ∈ Finset.range j, u i| ≤ A * Real.sqrt n)
    (hv : ∀ i ≤ sampleCount A, Real.sqrt n/A^3 < |kacEval u n (stripSite A n i)|) :
    realRootCount (kacPolynomial u n) (Icc (1-A/n) 1) ≤ (sampleCount A + 1)*sampleCount A := by
  let J := sampleCount A
  let y := stripSite A n
  let s (i : ℕ) := (3/4:ℝ)^i * (A/n)
  let P := kacPolynomial u n
  have ha' : 1 < A := by linarith
  have hp := zero_lt_one.trans ha'
  have hn' := Nat.cast_pos (α:=ℝ) |>.mpr hn
  have hs (i : ℕ) : 0 < s i := by unfold s; positivity
  have hm (i : ℕ) : s i*n = (3/4:ℝ)^i*A := by unfold s; field_simp
  have hs₂ (i : ℕ) : s i*n ≤ A := by
    rw [hm]
    exact mul_le_of_le_one_left hp.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hs₁ (i : ℕ) : s i ≤ 1 :=
    (mul_le_mul_iff_left₀ hn').mp (by rw [one_mul]; exact (hs₂ i).trans hna)
  have hf : realRootCount P (Icc (y J) 1) ≤ J := by
    have hsmall : s J*n ≤ 1 := by
      rw [hm]
      apply (mul_le_mul_of_nonneg_right (cover_budget ha') hp.le).trans
      rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one]
      simpa using pow_le_pow_right₀ ha'.le (by decide : 1 ≤ 8)
    rw [show Icc (y J) 1 = Icc (y J) (y J + s J) by
      change Icc (1-s J) 1 = Icc (1-s J) (1-s J + s J)
      rw [sub_add_cancel]]
    apply strip_root_bound ha' (hs _) _ (hv _ le_rfl)
    intro z hz
    exact strip_end_envelope ha he hpartial (hs J) (hs₁ J) hsmall
      (by simpa only [dist_zero_right] using (mem_sphere.mp hz).le)
  have hstep (i : ℕ) (hi : i < J) : realRootCount P (Icc (y i) (y (i+1))) ≤ J := by
    rw [show y (i+1) = y i + s i/4 by unfold y s stripSite; rw [pow_succ]; ring]
    apply strip_root_bound ha' (div_pos (hs i) (by norm_num)) _ (hv _ hi.le)
    intro z hz
    apply strip_envelope ha hpartial (hs i) (hs₁ i) (hs₂ i)
    rw [show s i / 2 = 2*(s i/4) by ring]
    simpa only [dist_zero_right] using (mem_sphere.mp hz).le
  have hu (j : ℕ) (hj : j ≤ J) :
      realRootCount P (Icc (y j) 1) ≤ (J-j+1)*J := by
    induction hj using Nat.decreasingInduction with
    | self => simpa using hf
    | of_succ j hj ih =>
      apply (realRootCount_Icc_split_le P (y j) (y (j+1)) 1).trans
      apply (Nat.add_le_add (hstep j hj) ih).trans
      rw [show J-j+1=1+(J-(j+1)+1) by omega,add_mul 1,one_mul]
  simpa only [y,stripSite,pow_zero,one_mul,Nat.sub_zero] using hu 0 (Nat.zero_le _)

end KacChapterSeven
