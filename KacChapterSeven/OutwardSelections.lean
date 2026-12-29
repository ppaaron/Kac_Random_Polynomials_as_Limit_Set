import KacChapterSeven.OutwardLateLead

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet

theorem safePrefix_mass {A : Set Path} (ha : MeasurableSet A) (n : ℕ) :
    ∀ᶠ k in atTop, outP.real A / 2 ≤ outP.real ((A ∩ prefixCut n k) ∩ safeBefore k n) := by
  letI := outP_probability
  have he : ∀ᵐ x ∂outP, ∀ᶠ k in atTop, x ∈ (A ∩ prefixCut n k) ∩ safeBefore k n ↔ x ∈ A := by
    filter_upwards with x
    filter_upwards [height_tendsto.eventually
      (eventually_ge_atTop ((∑ i ∈ Finset.range n, |x i|)*64)),
      scale_tendsto.eventually (eventually_ge_atTop (∑ i ∈ Finset.range n, |x i + shift|))] with k hk hs
    refine ⟨fun h => h.1.1,fun hx => ⟨⟨hx,(le_div_iff₀ (by norm_num : (0:ℝ) < 64)).mpr hk⟩,?_⟩⟩
    intro i hi
    exact (Finset.single_le_sum (f := fun i => |x i + shift|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr hi)).trans hs
  have ht := tendsto_measureReal_of_ae_eventually_mem_iff
    (fun k => (A ∩ prefixCut n k) ∩ safeBefore k n) A (fun k => (ha.inter (prefixCut_meas n k)).inter (safe_meas k n)) ha he
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := outP) (s := A)) with h|h
  · rw [← h,zero_div]
    exact Eventually.of_forall fun _ => measureReal_nonneg
  · exact ht.eventually (eventually_ge_nhds (half_lt_self h))

def selected (k : ℕ) := {x : Path | ∃ m : ℕ, height k ≤ m ∧ x ∈ safeBefore k m ∧
    realRootCount (kacPolynomial x m) {y | 1 < |y|} = 0}

theorem selected_meas (k : ℕ) : MeasurableSet (selected k) := by
  unfold selected
  simp only [setOf_exists,setOf_and]
  exact MeasurableSet.iUnion fun m => (MeasurableSet.const _).inter
    ((safe_meas _ _).inter ((measurable_realRootCount_kacPolynomial_exterior m)
      (measurableSet_singleton 0)))

theorem lateTrial_witness {k n : ℕ} {x : Path} (hsize : height k ≤ ((trials k / 2 : ℕ):ℝ))
    (hpre : x ∈ prefixCut n k) (hsafe : x ∈ safeBefore k n)
    (hx : suffix n x ∈ lateTrial k) : 
    ∃ l : Fin (trials k / 2), let m := n + (trials k / 2 + l.val)
      height k ≤ m ∧ x ∈ safeBefore k m ∧ height k/4 < x m ∧
      realRootCount (kacPolynomial x m) {y | 1 < |y|} = 0 := by
  obtain ⟨l,hl⟩ := mem_iUnion.mp hx
  let j := trials k / 2 + l.val
  have hj : suffix n x ∈ lateLead k j := hl
  have hlead : 16*markSize k < x (n+j) := hj.1.2
  rw [show 16*markSize k = height k/4 by unfold markSize; ring] at hlead
  refine ⟨l,hsize.trans (Nat.cast_le.mpr (by omega)),?_,hlead,?_⟩
  · intro i hi
    by_cases h : i < n
    · exact hsafe i h
    · have h' := hj.2 (i-n) (by omega)
      rwa [suffix,Nat.add_sub_of_le (le_of_not_gt h)] at h'
  have ht : 0 < markSize k := div_pos (height_pos k) (by norm_num)
  refine no_exterior (b := 3*markSize k) (by positivity) ?_ ?_
  · intro σ hs i hi
    have hsmall (l : ℕ) (hl : l ≤ n) :
        |∑ a ∈ Finset.range l, σ^a * x a| ≤ markSize k := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      simp_rw [abs_mul,abs_pow,hs,one_pow,one_mul]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hl)
        fun _ _ _ => abs_nonneg _).trans hpre
    by_cases h : i ≤ n
    · linarith only [hsmall i h,ht]
    · let r := i-n
      have hr : r ≤ j := by unfold r; omega
      have he : (∑ a ∈ Finset.range i, σ^a * x a) =
          (∑ a ∈ Finset.range n, σ^a * x a) +
            σ^n * ∑ a ∈ Finset.range r, σ^a * suffix n x a := by
        rw [show i = n+r by unfold r; omega, Finset.sum_range_add, Finset.mul_sum]
        simp only [suffix,pow_add,mul_assoc]
      rw [he]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_pow,hs,one_pow,one_mul]
      linarith only [hsmall n le_rfl,hj.1.1 σ hs r hr]
  · linarith only [show 16*markSize k < x (n+j) from hj.1.2,ht]


theorem lateTrial_selected {k n : ℕ} {x : Path} (hsize : height k ≤ ((trials k / 2 : ℕ):ℝ))
    (hpre : x ∈ prefixCut n k) (hsafe : x ∈ safeBefore k n)
    (hx : suffix n x ∈ lateTrial k) : x ∈ selected k := by
  obtain ⟨l,hm,hs,_,he⟩ := lateTrial_witness hsize hpre hsafe hx
  exact ⟨_,hm,hs,he⟩

theorem outward_selections : ∀ᵐ x ∂outP, ∃ᶠ k in atTop, x ∈ selected k := by
  letI := outP_probability
  refine cylinder_recurrence (P := outP) (E := selected) selected_meas ?_
  have hp : 0 < success/8 := div_pos success_positive (by norm_num)
  refine ⟨success/8/2,half_pos hp,fun S B hb N => ?_⟩
  let n := S.sup id + 1
  let A : Set Path := cylinder S B
  have ha : MeasurableSet A := hb.cylinder _
  obtain ⟨k,hk,ht,hc,hs⟩ := ((eventually_ge_atTop N).and
    (lateTrial_prob.and ((safePrefix_mass ha n).and lateTrial_size))).exists
  refine ⟨prefixCut n k ∩ safeBefore k n ∩ suffix n ⁻¹' lateTrial k,?_,?_⟩
  · rintro x ⟨⟨h₁,h₂⟩,h₃⟩
    exact ⟨k,hk,lateTrial_selected hs.1 h₁ h₂ h₃⟩
  · have hd : DependsBefore n ((cylinder S B ∩ prefixCut n k) ∩ safeBefore k n) := by
      intro x y h
      exact and_congr (cylinder_prefix (Nat.lt_succ_self _) x y h) (safe_local k n x y h)
    rw [← inter_assoc,← inter_assoc,prefix_suffix_probability
      ((ha.inter (prefixCut_meas n k)).inter (safe_meas k n)) hd (lateTrial_meas k)]
    exact (show success/8/2 * outP.real (cylinder S B) = outP.real A/2 * (success/8) by
      unfold A; ring).trans_le (mul_le_mul hc ht hp.le measureReal_nonneg)

end KacChapterSeven
