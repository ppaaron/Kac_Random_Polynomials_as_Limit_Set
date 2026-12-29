import KacLimitSet2611.KacOriginBandJointProduct

/-! A weighted extraction of disjoint blocks converts the rate for
each normalized prefix jet into an exponential rate in the total height. -/
open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators

namespace KacLimitSet2611

theorem measureReal_originBand_joint_le_exp_height
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ μ) (hm : ∀ i,Measurable (ξ i))
    (R : Finset ℕ) {a g c L : ℝ} (ha : 0 < a) (ha₁ : a < 16) (hg : 1 < g) (hL : 0 ≤ L)
    (w : ℕ → ℝ) (hw : ∀ r,0 < w r) (J : ℕ → ℕ)
    (hJ : ∀ r∈R,16*(w r+(r:ℝ)+1) ≤ a*g^(J r)*w r)
    (hRate : ∀ r∈R,L*((2*(J r:ℝ)+1)+(1-g⁻¹)⁻¹) ≤ c*min (r:ℝ) (w r))
    (F : ℕ → Finset ℕ) (q d : ℕ → ℕ) (ε : ℕ → ℝ)
    (hTail : ∀ r∈R, ∀ z : Fin (d r) → ℝ,
      μ.real {ω | ∀ j, |kacNormalizedLogJet (originBandParameter g r) (q r) (F r)
        (Finset.Ico (originBandLowerIndex a g r (w r)) (originBandUpperIndex g r (w r)))
        (fun i => ξ i ω) j-z j| ≤ ε r} ≤ Real.exp (-(c*w r*min (r:ℝ) (w r))))
    (A : Set Ω)
    (hA : ∀ ω∈A, ∀ r∈R, ∀ j : Fin (d r),
      |kacNormalizedLogJet (originBandParameter g r) (q r) (F r)
        (Finset.range (originBandUpperIndex g r (w r))) (fun i => ξ i ω) j| ≤ ε r) :
    μ.real A ≤ Real.exp (-(L*(∑ r∈R,w r))) := by
  obtain ⟨U,hUR,hU,hw'⟩ := exists_originCoefficientWindow_selection R w hw ha ha₁ hg J hJ
  let C (r : ℕ) := Real.exp (-(c*w r*min (r:ℝ) (w r)))
  let E (r : ℕ) := {ω | ∀ j : Fin (d r), |kacNormalizedLogJet (originBandParameter g r)
    (q r) (F r) (Finset.range (originBandUpperIndex g r (w r))) (fun i => ξ i ω) j| ≤ ε r}
  have hsub : A⊆⋂ r∈U,E r := by
    intro ω hω
    apply Set.mem_iInter₂.mpr
    intro r hr j
    exact hA ω hω r (hUR hr) j
  have hProb : μ.real (⋂ r∈U,E r) ≤ ∏ r∈U,C r :=
    measureReal_disjoint_originBand_jets_le_product hξ hm U ha ha₁ (zero_lt_one.trans hg)
      w hw hU F q d ε C (fun r => (Real.exp_pos _).le) (fun r hr => hTail r (hUR hr))
  refine (measureReal_mono hsub).trans (hProb.trans ?_)
  unfold C
  rw [←Real.exp_sum]
  apply Real.exp_le_exp.mpr
  rw [Finset.sum_neg_distrib]
  apply neg_le_neg
  have hW := mul_le_mul_of_nonneg_left hw' hL
  simp only [Finset.mul_sum] at hW ⊢
  refine hW.trans (Finset.sum_le_sum ?_)
  intro r hr
  have h := mul_le_mul_of_nonneg_right (hRate r (hUR hr)) (hw r).le
  convert h using 1 <;> ring

end KacLimitSet2611

