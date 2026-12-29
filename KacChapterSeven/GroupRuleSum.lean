import KacChapterSeven.GroupRule

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

variable {m b : Path} {L θ : ℝ} {M n r₀ : ℕ} {R : ℕ → Measure GapSample}
  {X₁ X₂ X₃ X₄ : GapWorld → ℝ} {U E : ℕ × ℕ → Set GapWorld}
  {K : Finset ℕ}

def groupBudget (L : ℝ) (n : ℕ) := 3*(0.015*rho L*Real.log n)

theorem group_rules_sum {x : Path} (hr : r₀ ≤ groupLevel n)
    (hu : ControlsThresholds (groupTops L M n) K Nat.cast U X₃)
    (he : ControlsThresholds (groupTops L M n) (countThresholds r₀ n) Nat.cast E X₄)
    (z : GapWorld) (d : ℕ → ℕ) (f : Path)
    (hd : (∑ i ∈ groupTops L M n, (d i:ℝ)) ≤ X₁ z)
    (hf : (∑ i ∈ groupTops L M n, f i) ≤ X₂ z)
    (hn : ∀ i ∈ groupTops L M n, 0 ≤ f i)
    (hg : ∀ i ∈ groupTops L M n, GroupRule m L M n i r₀ (d i)
      (thresholdCharge K U z i) (f i) x E z) :
    cappedGroups m L M n x ≤ groupAllowance L M n +
      32*((X₁ z+X₂ z)+(X₃ z+X₄ z)) := by
  let G := groupTops L M n
  have h := Finset.sum_le_sum (s:=G) (fun i hi => (hg i hi).bound (hn i hi) hr)
  have h₁ := Finset.sum_nonneg (s:=G) (f:=fun i => (d i:ℝ)) (fun _ _ => Nat.cast_nonneg _)
  have h₂ := Finset.sum_nonneg hn
  have h₃ := Finset.sum_nonneg (s:=G) (f:=fun i => (thresholdCharge K U z i:ℝ))
    (fun _ _ => Nat.cast_nonneg _)
  have h₄ := Finset.sum_nonneg (s:=G)
    (f:=fun i => (thresholdCharge (countThresholds r₀ n) E z i:ℝ)) (fun _ _ => Nat.cast_nonneg _)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at h
  rw [cappedGroups,groupAllowance,←Finset.mul_sum]
  dsimp only [G] at h h₁ h₃ h₄
  linarith only [h,h₁,h₂,h₃,h₄,hd,hf,hu.bound z,he.bound z]

def groupMeasure (m : Path) (L θ : ℝ) (n : ℕ) (R : ℕ → Measure GapSample) :=
  (gapTilt (Measure.infinitePi R) (gapArrayTotal L n) θ).prod (tableLaw m)

theorem group_estimate_of_rules (hr : r₀ ≤ groupLevel n)
    (h₁ : ExponentialCost (groupMeasure m L θ n R) X₁ 384 (groupBudget L n))
    (h₂ : ExponentialCost (groupMeasure m L θ n R) X₂ 384 (groupBudget L n))
    (h₃ : ExponentialCost (groupMeasure m L θ n R) X₃ 384 (groupBudget L n))
    (h₄ : ExponentialCost (groupMeasure m L θ n R) X₄ 384 (groupBudget L n))
    (hu : ControlsThresholds (groupTops L M n) K Nat.cast U X₃)
    (he : ControlsThresholds (groupTops L M n) (countThresholds r₀ n) Nat.cast E X₄)
    {F : Set GapWorld} (hF : (gapExperiment m R).real F ≤ (n:ℝ)^(-4:ℝ))
    (hs : ∀ᵐ z ∂gapExperiment m R, z ∉ F →
      ∃ (d : ℕ → ℕ) (f : Path), (∑ i ∈ groupTops L M n, (d i:ℝ)) ≤ X₁ z ∧
        (∑ i ∈ groupTops L M n, f i) ≤ X₂ z ∧ (∀ i ∈ groupTops L M n, 0 ≤ f i) ∧
        ∀ i ∈ groupTops L M n, GroupRule m L M n i r₀ (d i) (thresholdCharge K U z i)
          (f i) (gapPoints L n b z) E z) :
    GroupEstimate m b L θ M n R := by
  refine ⟨_,F,hF,cluster_cost_pool (L:=L) (n:=n) h₁ h₂ h₃ h₄,?_⟩
  filter_upwards [hs] with z hz
  intro hf
  obtain ⟨d,f,hd,hf',hn,hg⟩ := hz hf
  exact group_rules_sum hr hu he z d f hd hf' hn hg

end KacChapterSeven
