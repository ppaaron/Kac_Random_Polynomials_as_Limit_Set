import KacChapterSeven.DominantTerm

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet

def prefixCut (n k : ℕ) := {x : Path | ∑ i ∈ Finset.range n, |x i| ≤ markSize k}

theorem prefixCut_meas (n k : ℕ) : MeasurableSet (prefixCut n k) :=
  measurableSet_le (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).abs) measurable_const

theorem prefixCut_mass {A : Set Path} (ha : MeasurableSet A) (n : ℕ) :
    ∀ᶠ k in atTop, outP.real A / 2 ≤ outP.real (A ∩ prefixCut n k) := by
  letI := outP_probability
  have he : ∀ᵐ x ∂outP, ∀ᶠ k in atTop, x ∈ A ∩ prefixCut n k ↔ x ∈ A := by
    filter_upwards with x
    filter_upwards [height_tendsto.eventually
      (eventually_ge_atTop ((∑ i ∈ Finset.range n, |x i|)*64))] with k hk
    exact ⟨fun h => h.1,fun hx => ⟨hx, (le_div_iff₀ (by norm_num : (0:ℝ) < 64)).mpr hk⟩⟩
  have ht := tendsto_measureReal_of_ae_eventually_mem_iff
    (fun k => A ∩ prefixCut n k) A (fun k => ha.inter (prefixCut_meas n k)) ha he
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := outP) (s := A)) with h|h
  · rw [← h,zero_div]
    exact Eventually.of_forall fun _ => measureReal_nonneg
  · exact ht.eventually (eventually_ge_nhds (half_lt_self h))

theorem cylinder_prefix {S : Finset ℕ} {B : Set (S → ℝ)} {n k : ℕ}
    (hn : S.sup id < n) :
    DependsBefore n (cylinder S B ∩ prefixCut n k) := by
  intro x y he
  have hr : S.restrict x = S.restrict y := funext fun i =>
    he i.val ((Finset.le_sup (f := id) i.property).trans_lt hn)
  have hs : (∑ i ∈ Finset.range n, |x i|) = ∑ i ∈ Finset.range n, |y i| :=
    Finset.sum_congr rfl fun i hi => by rw [he i (Finset.mem_range.mp hi)]
  simp only [mem_inter_iff,cylinder,mem_preimage,hr,prefixCut,mem_setOf_eq,hs]

/-- The no-exterior-root part of Section 7.1 holds infinitely often for
the specified centred law, without conditional limit or root-count estimates. -/
theorem outward_no_exterior :
    ∀ᵐ x ∂iidCoefficientMeasure outwardLaw, ∃ᶠ m in atTop,
      realRootCount (kacPolynomial x m) {y | 1 < |y|} = 0 := by
  letI := outP_probability
  let E := fun m => {x | realRootCount (kacPolynomial x m) {y | 1 < |y|} = 0}
  refine cylinder_recurrence (P := outP) (E := E)
    (fun m => (measurable_realRootCount_kacPolynomial_exterior m)
      (measurableSet_singleton 0)) ?_
  refine ⟨success/2,half_pos success_positive,fun S B hb N => ?_⟩
  let n := max N (S.sup id + 1)
  have hn : S.sup id < n := (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  let A : Set Path := cylinder S B
  have ha : MeasurableSet A := hb.cylinder _
  obtain ⟨k,hk,hc⟩ := (trial_probability.and (prefixCut_mass ha n)).exists
  refine ⟨prefixCut n k ∩ suffix n ⁻¹' trialSet k,?_,?_⟩
  · rintro x ⟨h₁,h₂⟩
    obtain ⟨m,hm,he⟩ := trial_no_exterior h₁ h₂
    exact ⟨m,(le_max_left _ _).trans hm,he⟩
  · rw [← inter_assoc,prefix_suffix_probability (ha.inter (prefixCut_meas n k))
      (cylinder_prefix hn) (trial_meas k)]
    exact (show success/2 * outP.real (cylinder S B) = outP.real A/2 * success by
      unfold A; ring).trans_le (mul_le_mul hc hk success_positive.le measureReal_nonneg)

theorem outward_exterior_liminf :
    ∀ᵐ x ∂iidCoefficientMeasure outwardLaw,
      liminf (normalizedRootCount x {y | 1 < |y|}) atTop = 0 := by
  filter_upwards [outward_no_exterior] with x hx
  let F := normalizedRootCount x {y | 1 < |y|}
  have hf : ∃ᶠ n in atTop, F n ≤ 0 :=
    hx.mono fun n hn => by simp [F,normalizedRootCount,hn]
  have hlow : IsBoundedUnder (· ≥ ·) atTop F :=
    ⟨0, show ∀ᶠ n in atTop, 0 ≤ F n from Eventually.of_forall (normalizedRootCount_nonneg x {y | 1 < |y|})⟩
  exact le_antisymm (liminf_le_of_frequently_le hf hlow)
    (le_liminf_of_le (IsCoboundedUnder.of_frequently_le hf)
      (Eventually.of_forall (normalizedRootCount_nonneg x {y | 1 < |y|})))

end KacChapterSeven
