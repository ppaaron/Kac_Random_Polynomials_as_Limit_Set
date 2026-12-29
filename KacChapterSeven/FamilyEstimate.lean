import KacChapterSeven.ThresholdBudget

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem nearbyDepth_mono {r s : ℕ} (hr : 0 < r) (hrs : r ≤ s) :
    nearbyDepth r ≤ nearbyDepth s :=
  Nat.ceil_mono (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (Nat.cast_le.mpr hrs)) (by norm_num))

theorem group_estimate_of_families {m b : Path} {L θ : ℝ} {M n r₀ : ℕ}
    {R : ℕ → Measure GapSample} {X₁' X₂' : MarkTable → ℝ} {U E : ℕ × ℕ → Set GapWorld}
    {K : Finset ℕ} (hm : ∀ i, 2 ≤ m i) (hM : 10^16 ≤ M)
    (hR : IsProbabilityMeasure (gapTilt (Measure.infinitePi R) (gapArrayTotal L n) θ))
    (hr₀ : 0 < r₀) (hlog : 10^12 ≤ Real.log r₀) (hr : r₀ ≤ groupLevel n)
    (hg : (groupTops L M n).card * (4:ℝ) ≤ groupBudget L n)
    (h₁ : ExponentialCost (tableLaw m) X₁' 384 (groupBudget L n))
    (h₂ : ExponentialCost (tableLaw m) X₂' 384 (groupBudget L n))
    (hu : WindowFamily m (gapTilt (Measure.infinitePi R) (gapArrayTotal L n) θ)
      (groupTops L M n) K (referenceDepth M) (referenceRate M) U)
    (he : WindowFamily m (gapTilt (Measure.infinitePi R) (gapArrayTotal L n) θ)
      (groupTops L M n) (countThresholds r₀ n) nearbyDepth highRate E)
    {F : Set GapWorld} (hF : (gapExperiment m R).real F ≤ (n:ℝ)^(-4:ℝ))
    (hs : ∀ᵐ z ∂gapExperiment m R, z ∉ F →
      ∃ (d : ℕ → ℕ) (f : Path), (∑ i ∈ groupTops L M n, (d i:ℝ)) ≤ X₁' z.2 ∧
        (∑ i ∈ groupTops L M n, f i) ≤ X₂' z.2 ∧ (∀ i ∈ groupTops L M n, 0 ≤ f i) ∧
        ∀ i ∈ groupTops L M n, GroupRule m L M n i r₀ (d i) (thresholdCharge K U z i)
          (f i) (gapPoints L n b z) E z) :
    GroupEstimate m b L θ M n R := by
  letI := table_probability hm
  have hM' : 0 < M := by omega
  obtain ⟨Y₁,hy₁,hc₁⟩ := window_family_cost hu hm hM' hg (fun _ _ => (Real.exp_pos _).le)
    (fun _ _ _ _ hij => Nat.add_le_add_left hij _) (fun r _ => referenceRate_budget hM' r)
  have hpos (r) (hr : r ∈ countThresholds r₀ n) : 0 < r :=
    hr₀.trans_le (Finset.mem_Icc.mp hr).1
  obtain ⟨Y₂,hy₂,hc₂⟩ := window_family_cost he hm hM' hg (fun _ _ => (Real.exp_pos _).le)
    (fun i hi _ _ hij => nearbyDepth_mono (hpos i hi) hij)
    (fun r h => highRate_budget hM (hlog.trans (Real.log_le_log
      (by positivity) (Nat.cast_le.mpr (Finset.mem_Icc.mp h).1))))
  have hpr : MeasurePreserving Prod.snd (groupMeasure m L θ n R) (tableLaw m) :=
    measurePreserving_snd
  exact group_estimate_of_rules hr (h₁.pull hpr) (h₂.pull hpr) hy₁ hy₂ hc₁ hc₂ hF hs

end KacChapterSeven
