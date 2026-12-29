import KacLimitSet2611.GaussianSimpleZeros
import KacLimitSet2611.GaussianZeroIntervals
import KacLimitSet2611.SimpleZeroSign

/-! Gaussian zero counts are eventually exact counts of strict sign changes on uniform grids. -/

open MeasureTheory Filter Set Finset
open scoped Topology BigOperators

namespace KacLimitSet2611

noncomputable def gaussianGridStep (a b : ℝ) (m : ℕ) : ℝ := (b-a)/((m : ℝ)+1)

noncomputable def gaussianGridPoint (a b : ℝ) (m j : ℕ) : ℝ :=
  a + (j : ℝ) * gaussianGridStep a b m

noncomputable def gaussianGridSignCount (a b : ℝ) (m : ℕ) (ω : ℕ → ℝ) : ℕ :=
  ∑ j ∈ Finset.range (m+1), if gaussianRegularProcess (gaussianGridPoint a b m j) ω *
    gaussianRegularProcess (gaussianGridPoint a b m (j+1)) ω < 0 then 1 else 0

theorem gaussianGridPoint_zero (a b : ℝ) (m : ℕ) : gaussianGridPoint a b m 0 = a := by
  simp [gaussianGridPoint]

theorem gaussianGridPoint_last (a b : ℝ) (m : ℕ) : gaussianGridPoint a b m (m+1) = b := by
  rw [gaussianGridPoint, gaussianGridStep, Nat.cast_add, Nat.cast_one, ← mul_div_assoc,
    mul_div_cancel_left₀ (b-a) (by positivity : (m : ℝ)+1 ≠ 0)]
  ring

theorem gaussianGridPoint_mono {a b : ℝ} (hab : a ≤ b) (m : ℕ) :
    Monotone (gaussianGridPoint a b m) := by
  have hd : 0 ≤ gaussianGridStep a b m :=
    div_nonneg (sub_nonneg.mpr hab) (by positivity)
  intro i j hij
  have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hij' hd)

theorem gaussianGridPoint_succ_sub (a b : ℝ) (m j : ℕ) :
    gaussianGridPoint a b m (j+1) - gaussianGridPoint a b m j = gaussianGridStep a b m := by
  simp only [gaussianGridPoint,Nat.cast_add,Nat.cast_one]
  ring

theorem tendsto_gaussianGridStep (a b : ℝ) : Tendsto (gaussianGridStep a b) atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℕ => (m : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa only [gaussianGridStep,div_eq_mul_inv,mul_zero] using
    (tendsto_inv_atTop_zero.comp h).const_mul (b-a)

theorem gaussianGrid_no_endpoint_zero_ae (a b : ℝ) :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ m j : ℕ,
      gaussianRegularProcess (gaussianGridPoint a b m j) ω ≠ 0 :=
  ae_all_iff.mpr (fun m => ae_all_iff.mpr
    (fun j => gaussianRegularProcess_ne_zero_ae (gaussianGridPoint a b m j)))

theorem measurable_gaussianGridSignCount (a b : ℝ) (m : ℕ) :
    Measurable (gaussianGridSignCount a b m) := by
  unfold gaussianGridSignCount
  apply Finset.measurable_sum
  intro j _
  exact Measurable.ite (measurableSet_lt
    ((measurable_gaussianRegularProcess _).mul (measurable_gaussianRegularProcess _))
    measurable_const) measurable_const measurable_const

theorem gaussianIntervalZeroCount_gridSum {a b : ℝ} (hab : a ≤ b) (m : ℕ) (ω : ℕ → ℝ)
    (hω : ∀ j, gaussianRegularProcess (gaussianGridPoint a b m j) ω ≠ 0) (n : ℕ) :
    gaussianIntervalZeroCount a (gaussianGridPoint a b m n) ω =
      ∑ j ∈ Finset.range n,
        gaussianIntervalZeroCount (gaussianGridPoint a b m j) (gaussianGridPoint a b m (j+1)) ω := by
  induction n with
  | zero =>
    have hz : gaussianRegularProcess a ω ≠ 0 := by
      simpa only [gaussianGridPoint_zero] using hω 0
    simp [gaussianGridPoint_zero, gaussianIntervalZeroCount_self, hz]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hm := gaussianGridPoint_mono hab m
    exact gaussianIntervalZeroCount_add (by
      simpa only [gaussianGridPoint_zero] using hm (Nat.zero_le n)) (hm (Nat.le_succ n)) ω (hω n)

theorem gaussianGridSignCount_le_zeroCount_ae {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ m,
      gaussianGridSignCount a b m ω ≤ gaussianIntervalZeroCount a b ω := by
  filter_upwards [gaussianGrid_no_endpoint_zero_ae a b] with ω hω
  intro m
  have hs := gaussianIntervalZeroCount_gridSum hab m ω (hω m) (m+1)
  rw [gaussianGridPoint_last] at hs
  rw [hs, gaussianGridSignCount]
  apply Finset.sum_le_sum
  intro j _
  let l := gaussianGridPoint a b m j
  let r := gaussianGridPoint a b m (j+1)
  by_cases hn : gaussianRegularProcess l ω * gaussianRegularProcess r ω < 0
  · change (if gaussianRegularProcess l ω * gaussianRegularProcess r ω < 0 then 1 else 0) ≤ _
    rw [if_pos hn]
    obtain ⟨x,hx,hz⟩ := exists_zero_Icc_of_endpoint_mul_neg
      (gaussianGridPoint_mono hab m (Nat.le_succ j))
      (gaussianRegularProcess_continuous ω).continuousOn hn
    have h := Set.ncard_le_ncard (singleton_subset_iff.mpr (show x ∈
      {u | u ∈ Icc l r ∧ gaussianRegularProcess u ω = 0} from ⟨hx,hz⟩))
      (gaussianIntervalZeroCount_finite l r ω)
    simpa only [ncard_singleton] using h
  · change (if gaussianRegularProcess l ω * gaussianRegularProcess r ω < 0 then 1 else 0) ≤ _
    rw [if_neg hn]
    exact Nat.zero_le _

theorem gaussianGridSignCount_eventually_eq_ae {a b : ℝ} (hab : a < b) :
    ∀ᵐ ω ∂gaussianCoefficientMeasure, ∀ᶠ m in atTop,
      gaussianGridSignCount a b m ω = gaussianIntervalZeroCount a b ω := by
  filter_upwards [gaussianGrid_no_endpoint_zero_ae a b, gaussianRegularProcess_simple_zeros_ae]
    with ω hω hsimple
  let S := {x | x ∈ Icc a b ∧ gaussianRegularProcess x ω = 0}
  letI : Finite S := gaussianIntervalZeroCount_finite a b ω
  have hsep : ∀ᶠ m in atTop, ∀ x y : S, (x : ℝ) ≠ y →
      gaussianGridStep a b m < |(x : ℝ) - y| := by
    letI : Fintype S := Fintype.ofFinite S
    have hp (x y : S) : ∀ᶠ m in atTop, (x : ℝ) ≠ y →
        gaussianGridStep a b m < |(x : ℝ) - y| := by
      by_cases h : (x : ℝ) = y
      · exact Eventually.of_forall (fun _ hne => (hne h).elim)
      · exact ((tendsto_order.mp (tendsto_gaussianGridStep a b)).2 _
          (abs_pos.mpr (sub_ne_zero.mpr h))).mono (fun _ ht _ => ht)
    have hx (x : S) : ∀ᶠ m in atTop, ∀ y : S, (x : ℝ) ≠ y →
        gaussianGridStep a b m < |(x : ℝ) - y| := by
      simpa only [Finset.mem_univ, true_implies] using
        (Finset.eventually_all (Finset.univ : Finset S)).mpr (fun y _ => hp x y)
    simpa only [Finset.mem_univ, true_implies] using
      (Finset.eventually_all (Finset.univ : Finset S)).mpr (fun x _ => hx x)
  filter_upwards [hsep] with m hm
  have hs := gaussianIntervalZeroCount_gridSum hab.le m ω (hω m) (m+1)
  rw [gaussianGridPoint_last] at hs
  rw [hs, gaussianGridSignCount]
  apply Finset.sum_congr rfl
  intro j hj
  let l := gaussianGridPoint a b m j
  let r := gaussianGridPoint a b m (j+1)
  let T := {x | x ∈ Icc l r ∧ gaussianRegularProcess x ω = 0}
  have hmono := gaussianGridPoint_mono hab.le m
  have hleft : a ≤ l := by simpa only [gaussianGridPoint_zero] using hmono (Nat.zero_le j)
  have hright : r ≤ b := by
    simpa only [gaussianGridPoint_last] using hmono (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
  have hT : T ⊆ S := fun x hx => ⟨⟨hleft.trans hx.1.1, hx.1.2.trans hright⟩, hx.2⟩
  have huniq (x y : ℝ) (hx : x ∈ T) (hy : y ∈ T) : x = y := by
    by_contra hne
    have hsmall := hm ⟨x,hT hx⟩ ⟨y,hT hy⟩ hne
    have hdiam : |x-y| ≤ r-l := by
      rcases hx.1 with ⟨hlx,hxr⟩
      rcases hy.1 with ⟨hly,hyr⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hd : r-l = gaussianGridStep a b m := gaussianGridPoint_succ_sub a b m j
    exact (not_lt_of_ge (hd ▸ hdiam)) hsmall
  change (if gaussianRegularProcess l ω * gaussianRegularProcess r ω < 0 then 1 else 0) = T.ncard
  by_cases h : T.Nonempty
  · obtain ⟨x,hx⟩ := h
    have hT' : T = {x} := by
      ext y
      exact ⟨fun hy => mem_singleton_iff.mpr (huniq y x hy hx),
        fun hy => (mem_singleton_iff.mp hy).symm ▸ hx⟩
    have hi : x ∈ Ioo l r := by
      refine ⟨lt_of_le_of_ne hx.1.1 ?_, lt_of_le_of_ne hx.1.2 ?_⟩
      · intro he
        apply hω m j
        change gaussianRegularProcess l ω = 0
        simpa only [he] using hx.2
      · intro he
        apply hω m (j+1)
        change gaussianRegularProcess r ω = 0
        simpa only [he] using hx.2
    have he := endpoint_mul_neg_of_unique_simple_zero (gaussianRegularProcess_continuous ω)
      hi hx.2 (hsimple x hx.2) (fun y hy hz => huniq y x ⟨hy,hz⟩ hx)
    rw [if_pos he, hT', ncard_singleton]
  · have hn : ¬ gaussianRegularProcess l ω * gaussianRegularProcess r ω < 0 := by
      intro hneg
      obtain ⟨x,hx,hz⟩ := exists_zero_Icc_of_endpoint_mul_neg
        (hmono (Nat.le_succ j)) (gaussianRegularProcess_continuous ω).continuousOn hneg
      exact h ⟨x,hx,hz⟩
    rw [if_neg hn, Set.not_nonempty_iff_eq_empty.mp h, ncard_empty]

end KacLimitSet2611
