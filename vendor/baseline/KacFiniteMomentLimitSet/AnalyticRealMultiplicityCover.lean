import KacFiniteMomentLimitSet.AnalyticDiskMultiplicity

set_option autoImplicit false

open Complex Metric Set MeromorphicOn Finset

namespace KacFiniteMomentLimitSet

noncomputable def analyticRealIntervalOrder (f : ℂ → ℂ) (a b x : ℝ) : ℕ :=
  if x ∈ Icc a b then analyticOrderNatAt f (x : ℂ) else 0

noncomputable def analyticRealIntervalMultiplicity (f : ℂ → ℂ) (a b : ℝ) : ℕ :=
  ∑ᶠ x : ℝ, analyticRealIntervalOrder f a b x

theorem analyticRealIntervalOrder_finiteSupport_of_disk_cover {ι : Type*} [Fintype ι]
    {f : ℂ → ℂ} {a b : ℝ} (c : ι → ℂ) (R : ι → ℝ) (hR : ∀ i, 0 ≤ R i)
    (hf : ∀ i, AnalyticOnNhd ℂ f (closedBall (c i) (R i))) (hc : ∀ i, f (c i) ≠ 0)
    (hCover : ∀ x ∈ Icc a b, ∃ i, (x : ℂ) ∈ closedBall (c i) (R i)) :
    Function.HasFiniteSupport (analyticRealIntervalOrder f a b) := by
  classical
  have hFinite (i : ι) :
      ((fun x : ℝ => (x : ℂ)) ⁻¹' Function.support (fun z => divisor f (closedBall (c i) (R i)) z)).Finite :=
    Set.Finite.preimage Complex.ofReal_injective.injOn
      ((divisor f (closedBall (c i) (R i))).finiteSupport (isCompact_closedBall _ _))
  apply (Set.finite_iUnion hFinite).subset
  intro x hx
  change analyticRealIntervalOrder f a b x ≠ 0 at hx
  by_cases hxMem : x ∈ Icc a b
  · have hOrder : analyticOrderNatAt f (x : ℂ) ≠ 0 := by
      simpa only [analyticRealIntervalOrder, if_pos hxMem] using hx
    obtain ⟨i, hi⟩ := hCover x hxMem
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    change divisor f (closedBall (c i) (R i)) (x : ℂ) ≠ 0
    rw [analytic_disk_divisor_eq_natural_order (hR i) (hf i) (hc i) hi]
    exact_mod_cast hOrder
  · simp only [analyticRealIntervalOrder, if_neg hxMem, ne_eq, not_true_eq_false] at hx

theorem analyticRealIntervalMultiplicity_le_disk_cover {ι : Type*} [Fintype ι]
    {f : ℂ → ℂ} {a b : ℝ} (c : ι → ℂ) (R : ι → ℝ) (hR : ∀ i, 0 ≤ R i)
    (hf : ∀ i, AnalyticOnNhd ℂ f (closedBall (c i) (R i))) (hc : ∀ i, f (c i) ≠ 0)
    (hCover : ∀ x ∈ Icc a b, ∃ i, (x : ℂ) ∈ closedBall (c i) (R i)) :
    (analyticRealIntervalMultiplicity f a b : ℝ) ≤
      ∑ i, (((∑ᶠ z : ℂ, divisor f (closedBall (c i) (R i)) z) : ℤ) : ℝ) := by
  classical
  have hFinite := analyticRealIntervalOrder_finiteSupport_of_disk_cover c R hR hf hc hCover
  let S : Finset ℝ := hFinite.toFinset
  have hS (x : ℝ) (hx : x ∈ S) : x ∈ Icc a b := by
    have hNe : analyticRealIntervalOrder f a b x ≠ 0 := hFinite.mem_toFinset.mp hx
    by_contra hNot
    simp only [analyticRealIntervalOrder, if_neg hNot, ne_eq, not_true_eq_false] at hNe
  have hSupport : Function.support (analyticRealIntervalOrder f a b) ⊆ S :=
    fun _ hx => hFinite.mem_toFinset.mpr hx
  have hSum : analyticRealIntervalMultiplicity f a b = ∑ x ∈ S, analyticOrderNatAt f (x : ℂ) := by
    rw [analyticRealIntervalMultiplicity, finsum_eq_sum_of_support_subset _ hSupport]
    exact sum_congr rfl (fun x hx => by rw [analyticRealIntervalOrder, if_pos (hS x hx)])
  let T : Finset ℂ := S.image (fun x : ℝ => (x : ℂ))
  have hImage : (∑ z ∈ T, analyticOrderNatAt f z) = ∑ x ∈ S, analyticOrderNatAt f (x : ℂ) :=
    Finset.sum_image (fun _ _ _ _ h => Complex.ofReal_injective h)
  have hCoverT (z : ℂ) (hz : z ∈ T) : ∃ i, z ∈ closedBall (c i) (R i) := by
    obtain ⟨x, hx, hEq⟩ := mem_image.mp hz
    rw [← hEq]
    exact hCover x (hS x hx)
  have h := finite_disk_cover_multiplicity_bound c R hR hf hc T hCoverT
  rw [hImage, ← hSum] at h
  exact h

end KacFiniteMomentLimitSet
