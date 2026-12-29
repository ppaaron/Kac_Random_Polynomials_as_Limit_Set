import KacChapterSeven.GridScore

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet

theorem inner_grid_count {y : Path} (hy : StrictMono y) {a b : ℝ} (hb : Real.tanh b ≤ y 0)
    (ha : 0 < a) (hab : a ≤ b) {J : ℕ} (hJ : y J < 1)
    {n : ℕ} {X : Path} (hX : ∃ i ≤ n, X i ≠ 0) :
    signedPolynomialWindowCount X n a b + score y J n X ≤
      (realRootCount (kacPolynomial X n) (Ioo (-1) 1 \ {0}) : ℝ) := by
  have ht : 0 < Real.tanh a := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr ha) (Real.cosh_pos _)
  have htab : Real.tanh a ≤ Real.tanh b := tanh_mono_for_feature hab
  have hs : Icc (-(y J)) (-Real.tanh a) ∪ Icc (Real.tanh a) (y J) ⊆
      Ioo (-1:ℝ) 1 \ {0} := by
    intro t ht'
    rcases ht' with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ⟨⟨neg_lt_neg hJ |>.trans_le h₁,by linarith⟩,(show t ≠ 0 by linarith)⟩
    · exact ⟨⟨by linarith,h₂.trans_lt hJ⟩,(ht.trans_le h₁).ne'⟩
  have h := realRootCount_mono (kacPolynomial X n) hs
  have hx := kacPolynomial_ne_zero hX
  obtain ⟨i,hi,hi'⟩ := hX
  have hn : kacPolynomial (alternatingKacCoefficients X) n ≠ 0 :=
    kacPolynomial_signed_ne_zero hi hi' (by norm_num : (-1:ℝ) ≠ 0)
  rw [realRootCount_symmetricIcc_eq_add hx hn ht] at h
  have h₁ := flip_count hy hb htab J (kacPolynomial (signedKacCoefficients 1 X) n)
  have h₂ := flip_count hy hb htab J (kacPolynomial (signedKacCoefficients (-1) X) n)
  unfold signedPolynomialWindowCount score sideScore
  rw [add_add_add_comm]
  apply (add_le_add h₁ h₂).trans
  have he : signedKacCoefficients 1 X = X := by ext i; simp [signedKacCoefficients]
  rw [he]
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr h

theorem grid_roots {q u : ℝ} (hq : 0 < q) (hqu : q < u) (hq' : q < 1) :
    ∀ᶠ K in atTop, ∀ n : ℕ, K ≤ n → n < 2*K → ∀ (J : ℕ) (X : Path), (∃ i ≤ n, X i ≠ 0) →
      windowRoots q K n X + totalScore (gridY u K) J n X ≤
        (realRootCount (kacPolynomial X n) univ : ℝ) := by
  filter_upwards [grid_above hq hqu,short_geometry hq hq',eventually_gt_atTop 1]
    with K ha hg hk n hn hn' J X hX
  have hp : 0 < shortStart n := Real.rpow_pos_of_pos
    (Real.log_pos (by exact_mod_cast (show 1 < n by omega))) _
  have hr := grid_range (hq.trans hqu) hk
  have hY : StrictMono (gridY u K) := strictMono_nat_of_lt_succ (fun i => (hr i).2.2.2.2)
  have hc (Z : Path) := inner_grid_count (X:=Z) hY ha hp (hg n hn hn').1 (hr J).2.2.2.1 (n:=n)
  have h₁ := hc X hX
  have h₂ := hc (reverseKacCoefficients n X) (by
    obtain ⟨i,hi,hi'⟩ := hX
    exact ⟨n-i,Nat.sub_le _ _,by rwa [reverseKacCoefficients,Nat.sub_sub_self hi]⟩)
  rw [realRootCount_reverse_unit_eq_exterior] at h₂
  rw [windowRoots,totalScore,add_add_add_comm,realRootCount_inner_add_exterior,Nat.cast_add]
  exact add_le_add (h₁.trans (Nat.cast_le.mpr (realRootCount_mono _
    (diff_subset.trans Ioo_subset_Icc_self)))) h₂

end KacChapterSeven
