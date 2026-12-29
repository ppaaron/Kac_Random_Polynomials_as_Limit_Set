import KacChapterSeven.CoreGaussian

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem core_good {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (R D : ℕ) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ F : Set Path, gaussianCoefficientMeasure.real F ≤ δ ∧
      ∀ g ∉ F, RootPrefix n g ∧ SeriesGood (m n) g ∧
        JetSafe (logHorizon n) (startSite R n) (endSite D n) g ∧
        (gaussianIntervalZeroCount (startSite R n) (endSite D n) g:ℝ) ≤
          (1/(2*π)+ε)*Real.log n := by
  have hL : Tendsto (fun n : ℕ => Real.log n/2) atTop atTop :=
    tendsto_log_natCast_atTop.atTop_div_const (by norm_num)
  have hd' : 0 < δ/3 := by positivity
  filter_upwards [core_gaussian_good hm hd',horizon_growth.eventually (jet_exception_small hd'),
    forward_count_loss hL (show 0 < 2*ε by positivity) hd',site_order R D,eventually_ge_atTop 2,
    horizon_growth.eventually (eventually_ge_atTop 1)] with n h₁ h₂ h₃ h₄ hn ht
  let L := Real.log n/2
  let E := {g | (1/π+2*ε)*L < (gaussianIntervalZeroCount 0 L g:ℝ)}
  have h₅ : endSite D n ≤ L := sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ht))
  have h₆ : L ≤ logHorizon n := by
    unfold L
    linarith only [(horizon_compare hn).1,ht]
  obtain ⟨A,hA,hAg⟩ := h₁
  obtain ⟨B,hB,hBg⟩ := h₂ _ _ h₄.1 (h₅.trans h₆)
  refine ⟨A ∪ B ∪ E,?_,?_⟩
  · apply (measureReal_union_le _ _).trans
    apply (add_le_add ((measureReal_union_le _ _).trans (add_le_add hA hB)) h₃).trans
    linarith only
  · intro g hg
    obtain ⟨hp,hg'⟩ := hAg g (fun h => hg (Or.inl (Or.inl h)))
    refine ⟨hp,hg',hBg g (fun h => hg (Or.inl (Or.inr h))),?_⟩
    have h : (gaussianIntervalZeroCount 0 L g:ℝ) ≤ (1/π+2*ε)*L :=
      le_of_not_gt (fun h => hg (Or.inr h))
    apply ((Nat.cast_le.mpr (gaussian_count_subset h₄.1 h₅ g)).trans h).trans_eq
    unfold L
    ring

end KacChapterSeven
