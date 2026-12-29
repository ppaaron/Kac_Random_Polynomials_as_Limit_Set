import KacChapterSeven.OutwardDisk

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 Metric

def samplePoint (j : ℕ) := 1 - (3/4:ℝ)^j
def sampleCount (A : ℝ) := ⌈32 * Real.log A⌉₊

theorem sample_point_nn (i : ℕ) : 0 ≤ samplePoint i :=
  sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))

theorem cover_budget {A : ℝ} (ha : 1 < A) :
    (3/4:ℝ)^(sampleCount A) ≤ 1/A^8 := by
  let J := sampleCount A
  have hp := zero_lt_one.trans ha
  have hlog : Real.log (3/4) ≤ -(1/4) := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/4)]
  have hJ : 32 * Real.log A ≤ (J:ℝ) := Nat.le_ceil _
  have he : (J:ℝ) * Real.log (3/4) ≤ -((8:ℕ) * Real.log A) := by
    norm_num only [Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg J),hJ]
  have hu := Real.exp_le_exp_of_le he
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num),Real.exp_neg,Real.exp_nat_mul,
    Real.exp_log hp,← one_div] at hu
  exact hu

theorem sampleInterval_bound {n i : ℕ} {u : Path} {A b : ℝ} (ha : 1 < A) (hu : moderate A u n)
    (hu0 : u 0 ≠ 0) (hb : b ≤ 1-10/A) (hi : samplePoint i ≤ b)
    (hv : 1/A < |kacEval u n (samplePoint i)|) :
    realRootCount (kacPolynomial u n) (Icc (samplePoint i) (samplePoint (i+1))) ≤
      sampleCount A := by
  let s := (3/4:ℝ)^i
  let y := samplePoint i
  have hy := sample_point_nn i
  have hp := zero_lt_one.trans ha
  have hs : 0 < s := by unfold s; positivity
  have hdist : y+s/2 ≤ slowRadius A := by
    have hh : 10/A ≤ s := by
      unfold samplePoint at hi
      unfold s
      linarith only [hi,hb]
    unfold slowRadius y samplePoint
    change 1-s+s/2 ≤ _
    linarith only [hh,show 10/A=2*(5/A) by ring]
  have hM (z : ℂ) (hz : z ∈ sphere (0:ℂ) (s/2)) : ‖kacComplexEval u n ((y:ℂ)+z)‖ ≤ A^6 := by
    have hn : ‖z‖=s/2 := by simpa only [dist_zero_right] using mem_sphere.mp hz
    apply disk_upper ha hu
    apply (norm_add_le _ _).trans
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy,hn]
    exact hdist
  by_contra! hc
  rw [realRootCount_eq_ncard_kacEval_of_ne_zero (kacPolynomial_ne_zero_of_constant hu0 n),
    show samplePoint (i+1) = y+s/4 by unfold samplePoint y s; rw [samplePoint,pow_succ]; ring] at hc
  have ht := interval_value_bound hu0 (by positivity : 0 ≤ s/4) (by linarith : s/4 < s/2)
    hM hc.le (show y ∈ Icc y (y+s/4) from ⟨le_rfl,by linarith⟩)
  rw [show s/4/(s/2)=1/2 by field_simp; norm_num] at ht
  have hl := (pow_le_pow_left₀ (by norm_num) (by norm_num : (1:ℝ)/2 ≤ 3/4) _).trans (cover_budget ha)
  have hu' := ht.trans (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ A^6))
  apply (not_lt_of_ge (hu'.trans ?_)) hv
  rw [mul_one_div,div_le_div_iff₀ (by positivity) hp,one_mul,← pow_succ]
  exact pow_le_pow_right₀ ha.le (by decide)

theorem sample_cover {n : ℕ} {u : Path} {A b : ℝ} (ha : 1 < A) (hu : moderate A u n)
    (hu0 : u 0 ≠ 0) (hb : b ≤ 1-10/A)
    (hv : ∀ i < sampleCount A, samplePoint i ≤ b → 1/A < |kacEval u n (samplePoint i)|) :
    realRootCount (kacPolynomial u n) (Icc 0 b) ≤ sampleCount A ^ 2 := by
  let P := kacPolynomial u n
  let J := sampleCount A
  have hp := zero_lt_one.trans ha
  have hfirst : realRootCount P (Icc 0 0) = 0 := by
    unfold P
    rw [realRootCount_eq_ncard_kacEval_of_ne_zero (kacPolynomial_ne_zero_of_constant hu0 n)]
    rw [show {x | x ∈ Icc (0:ℝ) 0 ∧ kacEval u n x = 0} = ∅ from
      eq_empty_of_forall_notMem (by
        rintro x ⟨hx,hx'⟩
        have h : x = 0 := le_antisymm hx.2 hx.1
        rw [h,kacEval_zero] at hx'
        exact hu0 hx'),ncard_empty]
  have h (j : ℕ) (hj : j ≤ J) :
      realRootCount P (Icc 0 (min b (samplePoint j))) ≤ j * J := by
    induction j with
    | zero =>
      apply (realRootCount_mono P (Icc_subset_Icc le_rfl (show min b (samplePoint 0) ≤ 0 by
        simp [samplePoint]))).trans
      rw [hfirst,zero_mul]
    | succ i ih =>
      have hprev := ih (Nat.le_of_succ_le hj)
      rw [Nat.succ_mul]
      rcases le_total b (samplePoint i) with hi|hi
      · rw [min_eq_left hi] at hprev
        exact (realRootCount_mono P (Icc_subset_Icc le_rfl (min_le_left _ _))).trans
          (hprev.trans (Nat.le_add_right _ _))
      have hsub : Icc 0 (min b (samplePoint (i+1))) ⊆
          Icc 0 (min b (samplePoint i)) ∪ Icc (samplePoint i) (samplePoint (i+1)) := by
        rw [min_eq_right hi]
        intro z hz
        rcases le_total z (samplePoint i) with hz'|hz'
        · exact Or.inl ⟨hz.1,hz'⟩
        · exact Or.inr ⟨hz',hz.2.trans (min_le_right _ _)⟩
      exact (realRootCount_mono P hsub).trans ((realRootCount_union_le _ _ _).trans
        (Nat.add_le_add hprev (sampleInterval_bound ha hu hu0 hb hi (hv i hj hi))))
  have hend : b ≤ samplePoint J := by
    have hle : 1/A^8 ≤ 10/A := by
      rw [div_le_div_iff₀ (by positivity) hp,one_mul]
      linarith only [pow_le_pow_right₀ ha.le (by decide : 1 ≤ 8),hp,pow_one A]
    exact hb.trans (sub_le_sub_left ((cover_budget ha).trans hle) _)
  simpa only [min_eq_left hend,sq] using h J le_rfl

end KacChapterSeven
