import KacLimitSet2611.GaussianSmallTiltConcentration
import KacLimitSet2611.GaussianInnerWindow

/-! Any deterministic moving Gaussian windows whose lengths grow at
least linearly in the sequence index have the ordinary zero density. -/
open Filter MeasureTheory Set
open scoped Topology

namespace KacLimitSet2611

theorem ae_gaussianDegree_count_div_length_tendsto_of_linear_length
    (d : ℕ → ℤ) (a b : ℕ → ℝ) {c : ℝ} (hc : 0<c)
    (hlen : ∀ᶠ k : ℕ in atTop, c*(k:ℝ)≤b k-a k) :
    ∀ᵐ ω ∂gaussianBilateralMeasure, Tendsto
      (fun k => (gaussianDegreeIntervalZeroCount (d k) (a k) (b k) ω:ℝ)/(b k-a k))
      atTop (𝓝 (1/Real.pi)) := by
  let L (k : ℕ) := b k-a k
  let Y (k : ℕ) (ω : ℤ → ℝ) := (gaussianDegreeIntervalZeroCount (d k) (a k) (b k) ω:ℝ)/L k
  let ε (j : ℕ) := 1/((j:ℝ)+1)
  let E (j k : ℕ) := {ω : ℤ → ℝ | ε j≤|Y k ω-1/Real.pi|}
  have ht : Tendsto L atTop atTop := tendsto_atTop.mpr fun x => by
    have hK := (tendsto_id.const_mul_atTop hc).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop)
    filter_upwards [hlen,(tendsto_atTop.mp hK) x] with k hk hk'
    exact hk'.trans hk
  have hSum (j : ℕ) : Summable (fun k => gaussianBilateralMeasure.real (E j k)) := by
    obtain ⟨γ,hγ,hprob⟩ := gaussianZeroCount_exponential_deviation
      (ε:=ε j) (by unfold ε; positivity)
    let r := Real.exp (-γ*c)
    have hr : 0<r := Real.exp_pos _
    have hr₁ : r<1 := Real.exp_lt_one_iff.mpr (by nlinarith only [mul_pos hγ hc])
    apply ((summable_geometric_of_lt_one hr.le hr₁).mul_left 2).of_norm_bounded_eventually_nat
    filter_upwards [ht.eventually hprob,ht.eventually (eventually_gt_atTop (0:ℝ)),hlen] with k hP hk hLg
    have hab : a k<b k := sub_pos.mp hk
    let S : Set ℕ := {m | ε j≤|(m:ℝ)/L k-1/Real.pi|}
    have hS : MeasurableSet S := MeasurableSet.of_discrete
    have hMap := congrArg (fun μ : Measure ℕ => μ.real S)
      (gaussianDegreeIntervalZeroCount_map_eq_length (d k) hab)
    simp only [measureReal_def,Measure.map_apply
      (measurable_gaussianDegreeIntervalZeroCount _ _ _) hS,
      Measure.map_apply (measurable_gaussianIntervalZeroCount _ _) hS] at hMap
    rw [Real.norm_of_nonneg measureReal_nonneg]
    change gaussianBilateralMeasure.real (E j k) ≤ _
    change gaussianBilateralMeasure.real (E j k) =
      gaussianCoefficientMeasure.real {ω | ε j≤|gaussianZeroCount (L k) ω/(L k)-1/Real.pi|} at hMap
    rw [hMap]
    refine hP.trans ?_
    dsimp only [r]
    rw [←Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hLg hγ.le
    change c*(k:ℝ)≤L k at hLg
    nlinarith only [h]
  filter_upwards [ae_all_iff.mpr (fun j => ae_eventually_notMem_of_summable_measureReal (hSum j))]
    with ω hω
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hT : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨j,hj⟩ := (hT.eventually (eventually_lt_nhds hδ)).exists
  filter_upwards [hω j] with k hk
  rw [Real.dist_eq]
  exact (lt_of_not_ge hk).trans hj

theorem ae_gaussianDegree_exterior_div_log_tendsto_on_linear_log_subsequence
    (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    {a b : ℕ → ℝ}
    (hab : ∀ᶠ n : ℕ in atTop, 0≤a n ∧ a n<b n)
    (ha : Tendsto (fun n : ℕ => a n/Real.log n) atTop (𝓝 0))
    (hb : Tendsto (fun n : ℕ => (2*b n)/Real.log n) atTop (𝓝 1))
    {c : ℝ} (hc : 0<c) (hlog : ∀ᶠ k : ℕ in atTop, c*(k:ℝ)≤Real.log (s k:ℝ)) :
    ∀ᵐ ω ∂gaussianBilateralMeasure, Tendsto
      (fun k => (gaussianDegreeExteriorZeroCount (s k) (a (s k)) (b (s k)) ω:ℝ)/Real.log (s k:ℝ))
      atTop (𝓝 (1/Real.pi)) := by
  have hLen : ∀ᶠ k : ℕ in atTop, (c/2)*(k:ℝ)≤b (s k)-(-b (s k)) := by
    filter_upwards [hs.eventually (hb.eventually (eventually_gt_nhds (by norm_num : (1/2:ℝ)<1))),
      hs.eventually (eventually_ge_atTop (2:ℕ)),hlog] with k h₁ h₂ h₃
    have hl : 0<Real.log (s k:ℝ) := Real.log_pos (by exact_mod_cast (show 1<s k from by omega))
    have h := (lt_div_iff₀ hl).mp h₁
    linarith only [h,h₃]
  have hG := ae_gaussianDegree_count_div_length_tendsto_of_linear_length
    (fun k => (s k:ℤ)) (fun k => -b (s k)) (fun k => b (s k)) (half_pos hc) hLen
  filter_upwards [hG,ae_gaussianDegreeInner_count_div_log_tendsto_zero ha] with ω h₀ hInner
  let A (k : ℕ) := (gaussianDegreeExteriorZeroCount (s k) (a (s k)) (b (s k)) ω:ℝ)/Real.log (s k:ℝ)
  let I (k : ℕ) := (gaussianDegreeIntervalZeroCount (s k) (-(a (s k))) (a (s k)) ω:ℝ)/Real.log (s k:ℝ)
  let F (k : ℕ) := (gaussianDegreeIntervalZeroCount (s k) (-(b (s k))) (b (s k)) ω:ℝ)/Real.log (s k:ℝ)
  have hF : Tendsto F atTop (𝓝 (1/Real.pi)) := by
    have h := h₀.mul (hb.comp hs)
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [hLen,eventually_ge_atTop (1:ℕ)] with k hk hk'
    have hp : 0<b (s k)- -b (s k) :=
      (mul_pos (half_pos hc) (Nat.cast_pos.mpr (by omega : 0<k))).trans_le hk
    change (_/ (b (s k)- -b (s k)))*(2*b (s k)/Real.log (s k:ℝ))=_
    unfold F
    have hb₀ : b (s k)≠0 := by linarith only [hp]
    field_simp [hp.ne',hb₀]
    ring
  have hT := hF.sub (hInner.comp hs)
  rw [sub_zero] at hT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hT hF ?_ ?_
  · filter_upwards [hs.eventually hab] with k hk
    change F k-I k ≤ A k
    have h := gaussianDegreeIntervalZeroCount_le_exterior_add_inner (s k) hk.1 hk.2.le ω
    have h' := div_le_div_of_nonneg_right (Nat.cast_le.mpr h : (_:ℝ)≤_)
      (Real.log_natCast_nonneg (s k))
    rw [Nat.cast_add,add_div] at h'
    exact sub_le_iff_le_add.mpr h'
  · filter_upwards [hs.eventually hab] with k hk
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (gaussianDegreeExteriorZeroCount_le_interval (s k) hk.1 hk.2.le ω))
      (Real.log_natCast_nonneg (s k))

end KacLimitSet2611
