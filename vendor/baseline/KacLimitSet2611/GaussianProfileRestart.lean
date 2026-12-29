import KacLimitSet2611.GaussianDegreeProfile
import KacLimitSet2611.GaussianRestartJointBound

/-! The finite profile implies a lower central count on the separation
scale. An independently restarted degree supplies the corresponding tail. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KacLimitSet2611

theorem eventually_gaussianZeroCount_tail_pressure_le {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ x : ℝ,
      gaussianCoefficientMeasure.real {ω | x ≤ gaussianZeroCount L ω} ≤
        Real.exp (-s*x+(kacPressure s+δ)*L) := by
  have hp := (tendsto_order.mp (tendsto_gaussianZeroCount_cgf_positive s hs)).2
    (kacPressure s+δ) (lt_add_of_pos_right _ hδ)
  filter_upwards [eventually_gt_atTop (0:ℝ),hp] with L hL h x
  exact (measure_ge_le_exp_cgf x hs (integrable_exp_gaussianZeroCount L s)).trans
    (Real.exp_le_exp.mpr (add_le_add le_rfl ((div_lt_iff₀ hL).mp h).le))

theorem eventually_gaussianCenteredProfile_measure_upper {m : ℕ} (hm : 0 < m)
    {s a η δ : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop,
      gaussianCoefficientMeasure.real (centeredCountProfileEvent gaussianCenteredZeroCount m L a η) ≤
        Real.exp ((-(a*s-kacPressure s)+s*η+δ)*L) := by
  have hp := (tendsto_order.mp (tendsto_gaussianCenteredZeroCount_cgf_positive s hs)).2
    (kacPressure s+δ) (lt_add_of_pos_right _ hδ)
  filter_upwards [eventually_gt_atTop (0:ℝ),hp] with L hL h
  have hsub : centeredCountProfileEvent gaussianCenteredZeroCount m L a η ⊆
      {ω | (a-η)*L ≤ gaussianCenteredZeroCount L ω} :=
    fun _ hω => centeredCountProfile_full_lower hm hω
  calc
    _ ≤ _ := measureReal_mono hsub
    _ ≤ Real.exp (-s*((a-η)*L)+cgf (gaussianCenteredZeroCount L) gaussianCoefficientMeasure s) :=
      measure_ge_le_exp_cgf _ hs (integrable_exp_gaussianCenteredZeroCount hL s)
    _ ≤ Real.exp (-s*((a-η)*L)+(kacPressure s+δ)*L) :=
      Real.exp_le_exp.mpr (add_le_add le_rfl ((div_lt_iff₀ hL).mp h).le)
    _ = _ := by congr 1; ring

theorem exists_gaussianDegreeProfile_joint_restart_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (h : ℕ) (w L a η : ℝ) (m : ℕ),
      0 < h → 0 < m → 0 ≤ a → w < Real.log (h:ℝ) →
      Real.log (h:ℝ)-w ≤ L →
      let τ := Real.log (h:ℝ)-w
      let E (i : ℤ) := centeredCountProfileEvent (gaussianDegreeCenteredZeroCount i) m L a η
      gaussianBilateralMeasure.real (E n ∩ E (n+(h:ℤ))) ≤ gaussianBilateralMeasure.real (E n) *
        gaussianCoefficientMeasure.real {ω | a*τ-(η+a/m)*L ≤ gaussianZeroCount τ ω} +
          C*(1+τ^2)*Real.exp (-(Real.exp w)/3) := by
  obtain ⟨C,hC,hrestart⟩ := exists_gaussianDegree_central_count_restart_bound
  refine ⟨C,hC,?_⟩
  intro n h w L a η m hh hm ha hw hτL
  dsimp only
  let τ := Real.log (h:ℝ)-w
  let p := n+(h:ℤ)
  let T := a*τ-(η+a/m)*L
  let E (i : ℤ) := centeredCountProfileEvent (gaussianDegreeCenteredZeroCount i) m L a η
  let A := centeredCountProfileEvent pathCenteredZeroCount m L a η
  let X (ω : ℤ → ℝ) (u : ℝ) := gaussianDegreeProcess n u ω
  let N := gaussianDegreeIntervalZeroCount p (-(τ/2)) (τ/2)
  let k := ⌈T⌉₊
  have hτ : 0 < τ := sub_pos.mpr hw
  have hL : 0 < L := hτ.trans_le hτL
  have hA : MeasurableSet A := measurableSet_centeredCountProfileEvent
    measurable_pathCenteredZeroCount m L a η
  have hpath : ∀ᵐ ω ∂gaussianBilateralMeasure, ω∈E n ↔ X ω∈A :=
    gaussianDegreeCenteredProfile_ae_path n m hL.le a η
  let I : Set (ℤ → ℝ) := E n∩E p
  have hsub : I ≤ᵐ[gaussianBilateralMeasure] {ω | X ω∈A ∧ k≤N ω} := by
    filter_upwards [hpath] with ω hω
    rintro ⟨h₁,h₂⟩
    refine ⟨hω.mp h₁,?_⟩
    apply Nat.ceil_le.mpr
    change T ≤ gaussianDegreeCenteredZeroCount p τ ω
    exact centeredCountProfile_lower_at_length hm hL ha hτ.le hτL
      (gaussianDegreeCenteredZeroCount_mono p ω) h₂
  have hP : gaussianBilateralMeasure.real (X ⁻¹' A) = gaussianBilateralMeasure.real (E n) :=
    congrArg ENNReal.toReal (measure_congr (hpath.mono (fun _ hω => propext hω.symm)))
  have hc : {ω | k≤gaussianIntervalZeroCount 0 τ ω} =
      {ω | T ≤ gaussianZeroCount τ ω} := by
    ext ω
    exact Nat.ceil_le
  have hR := hrestart n h w hh hw k hA
  dsimp only at hR
  change gaussianBilateralMeasure.real {ω | X ω∈A ∧ k≤N ω} ≤
    gaussianBilateralMeasure.real (X ⁻¹' A)*
      gaussianCoefficientMeasure.real {ω | k≤gaussianIntervalZeroCount 0 τ ω}+
      C*(1+τ^2)*Real.exp (-(Real.exp w)/3) at hR
  rw [hP,hc] at hR
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans hR

end KacLimitSet2611
