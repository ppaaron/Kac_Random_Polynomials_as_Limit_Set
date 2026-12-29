import KacFiniteMomentLimitSet.AnalyticRealMultiplicityCover

set_option autoImplicit false

open Complex Metric Set Finset

namespace KacFiniteMomentLimitSet

def RegularAnalyticRealInterval (f : ℂ → ℂ) (a b : ℝ) : Prop :=
  (∀ x ∈ Icc a b, AnalyticAt ℂ f (x : ℂ) ∧ analyticOrderAt f (x : ℂ) ≠ ⊤) ∧
    {x : ℝ | x ∈ Icc a b ∧ f (x : ℂ) = 0}.Finite

theorem regular_analytic_real_interval_of_disk_cover {ι : Type*} [Fintype ι]
    {f : ℂ → ℂ} {a b : ℝ} (c : ι → ℂ) (R : ι → ℝ) (hR : ∀ i, 0 ≤ R i)
    (hf : ∀ i, AnalyticOnNhd ℂ f (closedBall (c i) (R i))) (hc : ∀ i, f (c i) ≠ 0)
    (hCover : ∀ x ∈ Icc a b, ∃ i, (x : ℂ) ∈ closedBall (c i) (R i)) :
    RegularAnalyticRealInterval f a b := by
  constructor
  · intro x hx
    obtain ⟨i, hi⟩ := hCover x hx
    have hcMem : c i ∈ closedBall (c i) (R i) := mem_closedBall_self (hR i)
    have hcOrder : analyticOrderAt f (c i) ≠ ⊤ := by
      rw [(hf i (c i) hcMem).analyticOrderAt_eq_zero.mpr (hc i)]
      exact ENat.zero_ne_top
    exact ⟨hf i (x : ℂ) hi, (hf i).analyticOrderAt_ne_top_of_isPreconnected
      (convex_closedBall (c i) (R i)).isPreconnected hcMem hi hcOrder⟩
  · apply (analyticRealIntervalOrder_finiteSupport_of_disk_cover c R hR hf hc hCover).subset
    intro x hx
    change analyticRealIntervalOrder f a b x ≠ 0
    rw [analyticRealIntervalOrder, if_pos hx.1]
    obtain ⟨i, hi⟩ := hCover x hx.1
    exact (analytic_disk_root_order_positive (hR i) (hf i) (hc i) hi hx.2).ne'

theorem regular_analytic_real_interval_root_card_le {f : ℂ → ℂ} {a b : ℝ}
    (hf : RegularAnalyticRealInterval f a b) :
    {x : ℝ | x ∈ Icc a b ∧ f (x : ℂ) = 0}.ncard ≤ analyticRealIntervalMultiplicity f a b := by
  classical
  let Z : Set ℝ := {x : ℝ | x ∈ Icc a b ∧ f (x : ℂ) = 0}
  have hSupport : Function.support (analyticRealIntervalOrder f a b) = Z := by
    ext x
    constructor
    · intro hx
      change analyticRealIntervalOrder f a b x ≠ 0 at hx
      have hxMem : x ∈ Icc a b := by
        by_contra hNot
        exact hx (by simp only [analyticRealIntervalOrder, if_neg hNot])
      refine ⟨hxMem, ?_⟩
      apply apply_eq_zero_of_analyticOrderNatAt_ne_zero
      simpa only [analyticRealIntervalOrder, if_pos hxMem] using hx
    · intro hx
      have hOrder := (hf.1 x hx.1).1.analyticOrderAt_ne_zero.mpr hx.2
      change analyticRealIntervalOrder f a b x ≠ 0
      rw [analyticRealIntervalOrder, if_pos hx.1]
      intro hNat
      apply hOrder
      rw [← Nat.cast_analyticOrderNatAt (hf.1 x hx.1).2, hNat]
      rfl
  have hSubset : Function.support (analyticRealIntervalOrder f a b) ⊆ hf.2.toFinset := by
    intro x hx
    apply hf.2.mem_toFinset.mpr
    change x ∈ Z
    rwa [← hSupport]
  rw [analyticRealIntervalMultiplicity, finsum_eq_sum_of_support_subset _ hSubset,
    Set.ncard_eq_toFinset_card _ hf.2]
  calc
    _ = ∑ _x ∈ hf.2.toFinset, 1 := by simp only [sum_const, smul_eq_mul, mul_one]
    _ ≤ _ := sum_le_sum (fun x hx => Nat.one_le_iff_ne_zero.mpr (by
      change x ∈ Function.support (analyticRealIntervalOrder f a b)
      rw [hSupport]
      exact hf.2.mem_toFinset.mp hx))

end KacFiniteMomentLimitSet
