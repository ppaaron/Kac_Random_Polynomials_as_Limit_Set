import KacChapterSeven.TrialMismatch

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def trialSuccess (K M m : ℕ) (c η : ℝ) (j : ℕ) : Set (ℤ → ℝ) :=
  ⋃ i : Fin M, centeredCountProfileEvent
    (gaussianDegreeCenteredZeroCount (trialDegree K M j i)) m (gaussianBlockWindow M) c η

theorem trialSuccess_meas (K M m : ℕ) (c η : ℝ) (j : ℕ) :
    MeasurableSet (trialSuccess K M m c η j) :=
  MeasurableSet.iUnion (fun _ => measurableSet_centeredCountProfileEvent
    (measurable_gaussianDegreeCenteredZeroCount _) _ _ _ _)

theorem trial_prob {m : ℕ} (hm : 0 < m) {c s η δ ε : ℝ} (ha : 0 ≤ c) (hs : 0 < s)
    (htilt : deriv kacPressure s=c) (hJ : 1 < c*s-kacPressure s) (hJ' : c*s-kacPressure s < 2)
    (hη : 0 < η) (hδ : 0 < δ) (hε : 0 < ε)
    (hslack : s*(η+c/m)+δ ≤ ε/8) :
    ∀ᶠ M : ℕ in atTop, ∀ K j, let J := c*s-kacPressure s
      (M:ℝ)^(1-J-3*ε)/lagCost J ≤ gaussianBilateralMeasure.real (trialSuccess K M m c η j) := by
  filter_upwards [rare_interval_probability hm ha hs htilt hJ hJ' hη hδ hε hslack]
    with M h K j
  have he (i : Fin M) :
      (trialStart K M j:ℤ)+M+i.val = (trialDegree K M j i:ℤ) := by simp [trialDegree]
  specialize h ((trialStart K M j:ℤ)+M)
  simp only [he] at h
  exact h

def trialBelow (K M : ℕ) (a : ℝ) := {g : ℤ → ℝ | ∀ n : ℕ, K ≤ n → n < 2*K →
  gaussianDegreeCenteredZeroCount (n:ℤ) (gaussianBlockWindow M) g < a*gaussianBlockWindow M}

theorem trialBelow_meas (K M : ℕ) (a : ℝ) : MeasurableSet (trialBelow K M a) := by
  unfold trialBelow
  simp only [setOf_forall]
  exact MeasurableSet.iInter (fun _ => MeasurableSet.iInter (fun _ =>
    MeasurableSet.iInter (fun _ => measurableSet_lt (measurable_gaussianDegreeCenteredZeroCount _ _)
      measurable_const)))

theorem miss_subset {K M m B : ℕ} {c η : ℝ} (hm : 0 < m) (hB : 2*M*B ≤ K) :
    gaussianBlockOriginal ⁻¹' trialBelow K M (c-η) ⊆
      (⋂ j ∈ Finset.range B, trialRow K M j ⁻¹' (trialSuccess K M m c η j)ᶜ) ∪
      ⋃ j ∈ Finset.range B, trialMismatch K M j := by
  intro g hg
  by_cases hx : g ∈ ⋃ j ∈ Finset.range B, trialMismatch K M j
  · exact Or.inr hx
  left
  apply mem_iInter₂.mpr
  intro j hj hp
  obtain ⟨i,hi⟩ := mem_iUnion.mp (show trialRow K M j g ∈ trialSuccess K M m c η j from hp)
  have he : gaussianDegreeCenteredZeroCount (trialDegree K M j i) (gaussianBlockWindow M)
      (gaussianBlockOriginal g) = gaussianDegreeCenteredZeroCount (trialDegree K M j i)
        (gaussianBlockWindow M) (trialRow K M j g) :=
    not_ne_iff.mp (fun hn => hx (mem_iUnion₂.mpr ⟨j,hj,mem_iUnion.mpr ⟨i,hn⟩⟩))
  have hr := trialDegree_range K M j i
  have htop : trialEnd K M j ≤ 2*K := by
    unfold trialEnd
    have h := (Nat.mul_le_mul_left (2*M) (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).trans hB
    change 2*M*(j+1) ≤ K at h
    omega
  have hl := hg _ hr.1 (hr.2.trans_le htop)
  rw [he] at hl
  exact hl.not_ge (centeredCountProfile_full_lower hm hi)

end KacChapterSeven
