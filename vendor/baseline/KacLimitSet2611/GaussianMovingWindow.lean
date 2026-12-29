import KacLimitSet2611.KacMainComparisonRate
import KacLimitSet2611.GaussianArrayShortCellCount

/-! A slowly moving Gaussian interval changes the zero count by at
most the two counts in its moving edge strips. -/
open Filter MeasureTheory Set
open scoped Topology

namespace KacLimitSet2611

private theorem ncard_le_other_add_edges {Z : Set ℝ} {a b c d : ℝ}
    (hC : (Icc c d ∩ Z).Finite)
    (hL : (Icc (min a c) (max a c) ∩ Z).Finite)
    (hR : (Icc (min b d) (max b d) ∩ Z).Finite) :
    (Icc a b ∩ Z).ncard ≤ (Icc c d ∩ Z).ncard +
      ((Icc (min a c) (max a c) ∩ Z).ncard+(Icc (min b d) (max b d) ∩ Z).ncard) := by
  let C := Icc c d ∩ Z
  let L := Icc (min a c) (max a c) ∩ Z
  let R := Icc (min b d) (max b d) ∩ Z
  have hsub : Icc a b ∩ Z ⊆ C ∪ (L ∪ R) := by
    rintro t ⟨ht,hz⟩
    by_cases hlow : c≤ t
    · by_cases hhigh : t≤ d
      · exact Or.inl ⟨⟨hlow,hhigh⟩,hz⟩
      · exact Or.inr (Or.inr ⟨⟨(min_le_right _ _).trans (le_of_not_ge hhigh),
          ht.2.trans (le_max_left _ _)⟩,hz⟩)
    · exact Or.inr (Or.inl ⟨⟨(min_le_left _ _).trans ht.1,
        (le_of_not_ge hlow).trans (le_max_right _ _)⟩,hz⟩)
  exact (ncard_le_ncard hsub (hC.union (hL.union hR))).trans
    ((ncard_union_le _ _).trans (Nat.add_le_add_left (ncard_union_le _ _) _))

theorem abs_gaussianIntervalZeroCount_sub_le_edge_counts (ξ : ℕ → ℝ) (a b c d : ℝ) :
    |(gaussianIntervalZeroCount a b ξ:ℝ)-(gaussianIntervalZeroCount c d ξ:ℝ)| ≤ (gaussianIntervalZeroCount (min a c) (max a c) ξ:ℝ)+
      (gaussianIntervalZeroCount (min b d) (max b d) ξ:ℝ) := by
  let Z := {t | gaussianRegularProcess t ξ=0}
  have hfin (u v : ℝ) : (Icc u v ∩ Z).Finite := gaussianIntervalZeroCount_finite u v ξ
  have h₁ := ncard_le_other_add_edges (hfin c d) (hfin (min a c) (max a c)) (hfin (min b d) (max b d))
  have h₂ := ncard_le_other_add_edges (hfin a b) (hfin (min c a) (max c a)) (hfin (min d b) (max d b))
  rw [min_comm c a,max_comm c a,min_comm d b,max_comm d b] at h₂
  have hcount (u v : ℝ) : (Icc u v ∩ Z).ncard=gaussianIntervalZeroCount u v ξ := rfl
  simp only [hcount] at h₁ h₂
  apply abs_le.mpr
  have h₁' := Nat.cast_le (α:=ℝ).mpr h₁
  have h₂' := Nat.cast_le (α:=ℝ).mpr h₂
  push_cast at h₁' h₂'
  constructor <;> linarith only [h₁',h₂']

theorem tendsto_gaussianMainCellRootThreshold_div_log :
    Tendsto (fun n : ℕ => (gaussianMainCellRootThreshold n:ℝ)/Real.log (n:ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_kacMainWindowStart_div_log (β:=3/4) (by norm_num)).const_mul (3:ℝ)
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall (fun n => div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n))
  · filter_upwards [eventually_mainRootThreshold_le_log_rpow] with n hn
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right hn (Real.log_natCast_nonneg n)

private theorem abs_sub_eq_max_sub_min (a b : ℝ) : max a b-min a b=|a-b| := by
  rcases le_total a b with h | h
  · rw [max_eq_right h,min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  · rw [max_eq_left h,min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]

theorem ae_gaussian_rows_moving_interval_count_comparison
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (g : ℕ → Ω → ℕ → ℝ) (hg : ∀ n, MeasurePreserving (g n) μ gaussianCoefficientMeasure)
    {a b c d : ℕ → ℝ}
    (ha : Tendsto (fun n => |a n-c n|) atTop (𝓝 0))
    (hb : Tendsto (fun n => |b n-d n|) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      ((gaussianIntervalZeroCount (a n) (b n) (g n ω):ℝ)-
        (gaussianIntervalZeroCount (c n) (d n) (g n ω):ℝ))/Real.log (n:ℝ)) atTop (𝓝 0) := by
  have hEdge {x y : ℕ → ℝ} (h : Tendsto (fun n => |x n-y n|) atTop (𝓝 0)) :
      ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
        gaussianIntervalZeroCount (min (x n) (y n)) (max (x n) (y n)) (g n ω) <
          gaussianMainCellRootThreshold n := by
    have hgeo : ∀ᶠ n : ℕ in atTop, ∀ _j : Fin 1,
        min (x n) (y n)≤ max (x n) (y n) ∧ max (x n) (y n)-min (x n) (y n)≤ 1 := by
      filter_upwards [h.eventually (eventually_le_nhds zero_lt_one)] with n hn j
      rw [abs_sub_eq_max_sub_min]
      exact ⟨(min_le_left _ _).trans (le_max_left _ _),hn⟩
    exact (ae_gaussian_row_shortCell_zeroCounts_lt_threshold g hg (fun _ => 1)
      (Eventually.of_forall (fun n => Nat.succ_le_succ (Nat.zero_le n))) (fun n _ => min (x n) (y n))
      (fun n _ => max (x n) (y n)) zero_lt_one le_rfl hgeo).mono
      (fun _ hω => hω.mono (fun _ hn => hn 0))
  filter_upwards [hEdge ha,hEdge hb] with ω hL hR
  have h := tendsto_gaussianMainCellRootThreshold_div_log.const_mul (2:ℝ)
  rw [mul_zero] at h
  have hbound : ∀ᶠ n : ℕ in atTop,
      |((gaussianIntervalZeroCount (a n) (b n) (g n ω):ℝ)-
        (gaussianIntervalZeroCount (c n) (d n) (g n ω):ℝ))/Real.log (n:ℝ)| ≤
      2*((gaussianMainCellRootThreshold n:ℝ)/Real.log (n:ℝ)) := by
    filter_upwards [hL,hR] with n hnL hnR
    rw [abs_div,abs_of_nonneg (Real.log_natCast_nonneg n),←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Real.log_natCast_nonneg n)
    refine (abs_gaussianIntervalZeroCount_sub_le_edge_counts _ _ _ _ _).trans ?_
    have h₁ : (gaussianIntervalZeroCount (min (a n) (c n)) (max (a n) (c n)) (g n ω):ℝ) ≤
        gaussianMainCellRootThreshold n := by exact_mod_cast hnL.le
    have h₂ : (gaussianIntervalZeroCount (min (b n) (d n)) (max (b n) (d n)) (g n ω):ℝ) ≤
        gaussianMainCellRootThreshold n := by exact_mod_cast hnR.le
    linarith only [h₁,h₂]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hbound,h.eventually (eventually_lt_nhds hε)] with n hn hsmall
  rw [Real.dist_eq,sub_zero]
  exact hn.trans_lt hsmall

end KacLimitSet2611
