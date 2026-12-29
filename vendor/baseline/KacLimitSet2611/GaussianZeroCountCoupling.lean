import KacLimitSet2611.GaussianFixedGrid
import KacLimitSet2611.GaussianShortWindowCount

/-! A quantitative comparison of the zero counts of two Gaussian paths
with the same marginal law, using only pointwise errors on a fixed grid. -/
open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace KacLimitSet2611

private theorem gaussianRegularProcess_smallBall_real (u ε : ℝ) (hε : 0 ≤ ε) :
    gaussianCoefficientMeasure.real {ω | |gaussianRegularProcess u ω| ≤ ε} ≤
      (2*(Real.sqrt (2*Real.pi))⁻¹)*ε := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (gaussianRegularProcess_smallBall u ε hε)
  rwa [ENNReal.toReal_ofReal (by positivity)] at h

theorem exists_gaussianZeroCount_coupling_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (f g : Ω → ℕ → ℝ),
      MeasurePreserving f μ gaussianCoefficientMeasure →
      MeasurePreserving g μ gaussianCoefficientMeasure →
      ∀ {a b : ℝ}, a < b → ∀ (m : ℕ) (ε : ℝ), 0 ≤ ε →
      μ.real {ω | gaussianIntervalZeroCount a b (f ω) ≠ gaussianIntervalZeroCount a b (g ω)} ≤
        μ.real {ω | ∃ j : Fin (m+2), ε <
          |gaussianRegularProcess (gaussianGridPoint a b m j) (f ω) -
            gaussianRegularProcess (gaussianGridPoint a b m j) (g ω)|} +
        ((m:ℝ)+2)*((2*(Real.sqrt (2*Real.pi))⁻¹)*ε) +
        2*((m:ℝ)+1)*(C*(gaussianGridStep a b m)^2) := by
  obtain ⟨C,hC,h2⟩ := exists_gaussianIntervalZeroCount_two_bound
  refine ⟨C,hC,?_⟩
  intro Ω _ μ _ f g hf hg a b hab m ε hε
  let x := gaussianGridPoint a b m
  let F (ω : Ω) (j : ℕ) := gaussianRegularProcess (x j) (f ω)
  let G (ω : Ω) (j : ℕ) := gaussianRegularProcess (x j) (g ω)
  let A := {ω | ∃ j : Fin (m+2), ε < |F ω j-G ω j|}
  let B (j : Fin (m+2)) := {ω | |F ω j| ≤ ε}
  let D (z : Ω → ℕ → ℝ) (j : Fin (m+1)) :=
    {ω | 2 ≤ gaussianIntervalZeroCount (x j) (x ((j:ℕ)+1)) (z ω)}
  let H := A ∪ (⋃ j, B j) ∪ ((⋃ j, D f j) ∪ (⋃ j, D g j))
  have extend (z : Ω → ℕ → ℝ) (hz : MeasurePreserving z μ gaussianCoefficientMeasure) :
      ∀ᵐ ω ∂μ, (∀ j, gaussianRegularProcess (x j) (z ω) ≠ 0) ∧
        (∀ t, gaussianRegularProcess t (z ω) = 0 →
          deriv (fun u => gaussianRegularProcess u (z ω)) t ≠ 0) := by
    apply ae_of_ae_map (p := fun η =>
      (∀ j, gaussianRegularProcess (x j) η ≠ 0) ∧ (∀ t, gaussianRegularProcess t η = 0 →
        deriv (fun u => gaussianRegularProcess u η) t ≠ 0)) hz.aemeasurable
    rw [hz.map_eq]
    filter_upwards [gaussianGrid_no_endpoint_zero_ae a b, gaussianRegularProcess_simple_zeros_ae]
      with ω h1 hs
    exact ⟨h1 m,hs⟩
  have hsub : {ω | gaussianIntervalZeroCount a b (f ω) ≠ gaussianIntervalZeroCount a b (g ω)}
      ≤ᵐ[μ] H := by
    filter_upwards [extend f hf,extend g hg] with ω hf' hg'
    change (gaussianIntervalZeroCount a b (f ω) ≠ gaussianIntervalZeroCount a b (g ω)) → ω ∈ H
    intro hne
    by_contra h
    have hA : ω ∉ A := fun he => h (Or.inl (Or.inl he))
    have hB : ω ∉ ⋃ j, B j := fun he => h (Or.inl (Or.inr he))
    have hDf : ω ∉ ⋃ j, D f j := fun he => h (Or.inr (Or.inl he))
    have hDg : ω ∉ ⋃ j, D g j := fun he => h (Or.inr (Or.inr he))
    have small (z : Ω → ℕ → ℝ) (hz : ω ∉ ⋃ j, D z j) :
        ∀ j < m+1, gaussianIntervalZeroCount (x j) (x (j+1)) (z ω) ≤ 1 := by
      intro j hj
      by_contra hn
      exact hz (mem_iUnion.mpr ⟨⟨j,hj⟩, by
        change 2 ≤ gaussianIntervalZeroCount (x j) (x (j+1)) (z ω)
        omega⟩)
    have hgrid := gaussianGridSignCount_eq_of_close (a := a) (b := b) hε m (f ω) (g ω)
      (fun j hj => lt_of_not_ge (fun he => hB (mem_iUnion.mpr
        ⟨⟨j,by omega⟩,he⟩))) (fun j hj => le_of_not_gt (fun he => hA ⟨⟨j,by omega⟩,he⟩))
    have hfc := gaussianGridSignCount_eq_zeroCount_of_cell_le_one hab.le m (f ω)
      hf'.1 hf'.2 (small f hDf)
    have hgc := gaussianGridSignCount_eq_zeroCount_of_cell_le_one hab.le m (g ω)
      hg'.1 hg'.2 (small g hDg)
    exact hne (hfc.symm.trans (hgrid.trans hgc))
  have hB : μ.real (⋃ j, B j) ≤ ((m:ℝ)+2)*((2*(Real.sqrt (2*Real.pi))⁻¹)*ε) := by
    apply (measureReal_iUnion_fintype_le B).trans
    have hball (j : Fin (m+2)) :
        μ.real (B j) ≤ (2*(Real.sqrt (2*Real.pi))⁻¹)*ε := by
      change μ.real (f ⁻¹' {η | |gaussianRegularProcess (x j) η| ≤ ε}) ≤ _
      rw [hf.measureReal_preimage (measurableSet_le (measurable_gaussianRegularProcess _).abs
        measurable_const).nullMeasurableSet]
      exact gaussianRegularProcess_smallBall_real _ ε hε
    calc
      _ ≤ ∑ _ : Fin (m+2), (2*(Real.sqrt (2*Real.pi))⁻¹)*ε :=
        Finset.sum_le_sum (fun j _ => hball j)
      _ = _ := by simp
  have hD (z : Ω → ℕ → ℝ) (hz : MeasurePreserving z μ gaussianCoefficientMeasure) :
      μ.real (⋃ j, D z j) ≤ ((m:ℝ)+1)*(C*(gaussianGridStep a b m)^2) := by
    apply (measureReal_iUnion_fintype_le (D z)).trans
    have hd (j : Fin (m+1)) : μ.real (D z j) ≤ C*(gaussianGridStep a b m)^2 := by
      have hx : x j < x ((j:ℕ)+1) := by
        apply sub_pos.mp
        rw [show x ((j:ℕ)+1)-x j = gaussianGridStep a b m from gaussianGridPoint_succ_sub ..]
        exact div_pos (sub_pos.mpr hab) (by positivity)
      change μ.real (z ⁻¹' {η | 2 ≤ gaussianIntervalZeroCount (x j) (x ((j:ℕ)+1)) η}) ≤ _
      rw [hz.measureReal_preimage (measurableSet_le measurable_const
        (measurable_gaussianIntervalZeroCount _ _)).nullMeasurableSet,
        ← gaussianGridPoint_succ_sub a b m j]
      exact h2 _ _ hx
    calc
      _ ≤ ∑ _ : Fin (m+1), C*(gaussianGridStep a b m)^2 :=
        Finset.sum_le_sum (fun j _ => hd j)
      _ = _ := by simp
  have hμ := ENNReal.toReal_mono (measure_ne_top μ H) (measure_mono_ae hsub)
  have hu : μ.real H ≤ μ.real A + μ.real (⋃ j, B j) +
      (μ.real (⋃ j, D f j)+μ.real (⋃ j, D g j)) := by
    apply (measureReal_union_le _ _).trans
    exact add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)
  have hb := hD f hf
  have hc := hD g hg
  change _ ≤ μ.real A + ((m:ℝ)+2)*((2*(Real.sqrt (2*Real.pi))⁻¹)*ε) +
    2*((m:ℝ)+1)*(C*(gaussianGridStep a b m)^2)
  refine hμ.trans (hu.trans ?_)
  calc
    _ ≤ μ.real A + ((m:ℝ)+2)*((2*(Real.sqrt (2*Real.pi))⁻¹)*ε) +
        (((m:ℝ)+1)*(C*(gaussianGridStep a b m)^2) +
          ((m:ℝ)+1)*(C*(gaussianGridStep a b m)^2)) :=
      add_le_add (add_le_add le_rfl hB) (add_le_add hb hc)
    _ = _ := by ring

end KacLimitSet2611
