import Mathlib

set_option autoImplicit false

open Complex Metric Set MeromorphicOn Finset

namespace KacFiniteMomentLimitSet

theorem finset_int_sum_le_finsum_of_nonnegative {α : Type*} (S : Finset α) (f : α → ℤ)
    (hf : Function.HasFiniteSupport f) (hf₀ : ∀ x, 0 ≤ f x) :
    (∑ x ∈ S, f x) ≤ ∑ᶠ x, f x := by
  classical
  have hSupport : Function.support f ⊆ (S ∪ hf.toFinset : Finset α) := by
    intro x hx
    exact mem_union_right S (hf.mem_toFinset.mpr hx)
  rw [finsum_eq_sum_of_support_subset f hSupport]
  exact sum_le_sum_of_subset_of_nonneg (subset_union_left) (fun x _ _ => hf₀ x)

theorem analytic_disk_divisor_eq_natural_order {f : ℂ → ℂ} {c z : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0)
    (hz : z ∈ closedBall c R) : divisor f (closedBall c R) z = (analyticOrderNatAt f z : ℤ) := by
  have hcMem : c ∈ closedBall c R := mem_closedBall_self hR
  have hcOrder : analyticOrderAt f c ≠ ⊤ := by
    rw [(hf c hcMem).analyticOrderAt_eq_zero.mpr hc]
    exact ENat.zero_ne_top
  have hzOrder := hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c R).isPreconnected hcMem hz hcOrder
  rw [hf.divisor_apply hz, ← Nat.cast_analyticOrderNatAt hzOrder]
  rfl

theorem analytic_disk_root_order_positive {f : ℂ → ℂ} {c z : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0)
    (hz : z ∈ closedBall c R) (hZero : f z = 0) : 0 < analyticOrderNatAt f z := by
  have hcMem : c ∈ closedBall c R := mem_closedBall_self hR
  have hcOrder : analyticOrderAt f c ≠ ⊤ := by
    rw [(hf c hcMem).analyticOrderAt_eq_zero.mpr hc]
    exact ENat.zero_ne_top
  have hzOrder := hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c R).isPreconnected hcMem hz hcOrder
  have hNe : analyticOrderAt f z ≠ 0 := (hf z hz).analyticOrderAt_ne_zero.mpr hZero
  apply Nat.pos_of_ne_zero
  intro hNat
  apply hNe
  rw [← Nat.cast_analyticOrderNatAt hzOrder, hNat]
  rfl

theorem finite_analytic_disk_multiplicity_bound {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0)
    (S : Finset ℂ) (hS : ∀ z ∈ S, z ∈ closedBall c R) :
    ((∑ z ∈ S, analyticOrderNatAt f z : ℕ) : ℝ) ≤
      (((∑ᶠ z : ℂ, divisor f (closedBall c R) z) : ℤ) : ℝ) := by
  have hFinite := (divisor f (closedBall c R)).finiteSupport (isCompact_closedBall c R)
  have hPartial := finset_int_sum_le_finsum_of_nonnegative S
    (fun z => divisor f (closedBall c R) z) hFinite (fun z => hf.divisor_nonneg z)
  have hEquality : (∑ z ∈ S, divisor f (closedBall c R) z) =
      (∑ z ∈ S, (analyticOrderNatAt f z : ℤ)) :=
    sum_congr rfl (fun z hz => analytic_disk_divisor_eq_natural_order hR hf hc (hS z hz))
  rw [hEquality] at hPartial
  exact_mod_cast hPartial

theorem finite_analytic_disk_root_card_bound {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0)
    (S : Finset ℂ) (hS : ∀ z ∈ S, z ∈ closedBall c R) (hZero : ∀ z ∈ S, f z = 0) :
    (S.card : ℝ) ≤ (((∑ᶠ z : ℂ, divisor f (closedBall c R) z) : ℤ) : ℝ) := by
  have hCard : S.card ≤ ∑ z ∈ S, analyticOrderNatAt f z := by
    calc
      _ = ∑ _z ∈ S, 1 := by simp only [sum_const, smul_eq_mul, mul_one]
      _ ≤ _ := sum_le_sum (fun z hz => analytic_disk_root_order_positive hR hf hc (hS z hz) (hZero z hz))
  exact (show (S.card : ℝ) ≤ ((∑ z ∈ S, analyticOrderNatAt f z : ℕ) : ℝ) by exact_mod_cast hCard).trans
    (finite_analytic_disk_multiplicity_bound hR hf hc S hS)

theorem finite_disk_cover_multiplicity_bound {ι : Type*} [Fintype ι]
    {f : ℂ → ℂ} (c : ι → ℂ) (R : ι → ℝ) (hR : ∀ i, 0 ≤ R i)
    (hf : ∀ i, AnalyticOnNhd ℂ f (closedBall (c i) (R i))) (hc : ∀ i, f (c i) ≠ 0)
    (S : Finset ℂ) (hCover : ∀ z ∈ S, ∃ i, z ∈ closedBall (c i) (R i)) :
    ((∑ z ∈ S, analyticOrderNatAt f z : ℕ) : ℝ) ≤
      ∑ i, (((∑ᶠ z : ℂ, divisor f (closedBall (c i) (R i)) z) : ℤ) : ℝ) := by
  classical
  have hPoint (z : ℂ) (hz : z ∈ S) : (analyticOrderNatAt f z : ℝ) ≤
      ∑ i, if z ∈ closedBall (c i) (R i) then (analyticOrderNatAt f z : ℝ) else 0 := by
    obtain ⟨i, hi⟩ := hCover z hz
    have h := single_le_sum (fun j (_hj : j ∈ (univ : Finset ι)) =>
      show 0 ≤ (if z ∈ closedBall (c j) (R j) then (analyticOrderNatAt f z : ℝ) else 0) by positivity) (mem_univ i)
    simpa only [if_pos hi] using h
  have hCell (i : ι) :
      (∑ z ∈ S, if z ∈ closedBall (c i) (R i) then (analyticOrderNatAt f z : ℝ) else 0) ≤
      (((∑ᶠ z : ℂ, divisor f (closedBall (c i) (R i)) z) : ℤ) : ℝ) := by
    simpa only [Nat.cast_sum, sum_filter, apply_ite, Nat.cast_zero] using
      finite_analytic_disk_multiplicity_bound (hR i) (hf i) (hc i)
        (S.filter (fun z => z ∈ closedBall (c i) (R i))) (fun z hz => (mem_filter.mp hz).2)
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ z ∈ S, ∑ i, if z ∈ closedBall (c i) (R i) then (analyticOrderNatAt f z : ℝ) else 0 :=
      sum_le_sum hPoint
    _ = ∑ i, ∑ z ∈ S, if z ∈ closedBall (c i) (R i) then (analyticOrderNatAt f z : ℝ) else 0 := sum_comm
    _ ≤ _ := sum_le_sum (fun i _ => hCell i)

end KacFiniteMomentLimitSet
