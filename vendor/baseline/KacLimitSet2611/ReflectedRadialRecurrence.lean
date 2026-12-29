import KacLimitSet2611.ReflectedPotentialEscape
import KacLimitSet2611.IidReflectedReset
import KacLimitSet2611.IidRecurrence

/-! A downward drift outside a bounded region and a positive-probability
finite reset protocol force infinitely many returns to the origin. -/
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace KacLimitSet2611

private theorem coordinates_le_exp_of_lindleyPotential_le {a R : ℝ} (ha : 0 ≤ a)
    {w : ℝ × ℝ} (h : lindleyPotential a w ≤ R) : w.1 ≤ Real.exp R ∧ w.2 ≤ Real.exp R := by
  have hQ := radius_le_exp_of_potential_le ha h
  constructor
  · apply le_trans _ hQ
    unfold lindleyRadius pairSqLength
    nlinarith only [sq_nonneg (w.1-1/2), sq_nonneg w.2]
  · apply le_trans _ hQ
    unfold lindleyRadius pairSqLength
    nlinarith only [sq_nonneg (w.2-1/2), sq_nonneg w.1]

private theorem exists_reset_block_length {r : ℝ} (hr : 0 < r) (L : ℝ) :
    ∃ m : ℕ, 0 < m ∧ L ≤ (m:ℝ)*r := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 (L/r))
  refine ⟨m, Nat.cast_pos.mp ((le_max_left _ _).trans_lt hm),?_⟩
  exact (div_le_iff₀ hr).mp ((le_max_right _ _).trans hm.le)

theorem ae_frequent_low_lindleyPotential {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ × ℝ}
    (hm : ∀ n, Measurable (Z n)) (hZ : ∀ n, MemLp (Z n) 2 μ) (hi : iIndepFun Z μ)
    (hid : ∀ n, IdentDistrib (Z n) (Z 0) μ μ)
    {a R r : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R) (hr : 0 < r)
    (hpH : 0 < μ ((Z 0) ⁻¹' horizontalResetCone r))
    (hpV : 0 < μ ((Z 0) ⁻¹' verticalResetCone r))
    (hDrift : ∀ n w, R < lindleyPotential a w →
      (∫ ω, lindleyPotential a (reflectedNoiseStep w (Z n ω)) ∂μ) ≤ lindleyPotential a w) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, lindleyPotential a (reflectedWalk (fun j => Z j ω) n) ≤ R := by
  have hA := ae_all_iff.mpr (ae_bounded_potential_of_no_low hm hZ hi ha hDrift)
  have hB := ae_all_iff.mpr (ae_frequent_reflectedResetBlocks hm hi hid hpH hpV)
  filter_upwards [hA,hB] with ω hω hres
  let V := lindleyPotential a
  let W := reflectedWalk (fun j => Z j ω)
  apply frequently_atTop.mpr
  intro N
  by_contra hn
  have hhigh (t : ℕ) : R < V (W (N+t)) :=
    lt_of_not_ge (fun h => hn ⟨N+t,by omega,h⟩)
  obtain ⟨B,hBound⟩ := hω N hhigh
  obtain ⟨m,hm0,hmL⟩ := exists_reset_block_length hr (Real.exp B)
  obtain ⟨k,hk,hBlock⟩ := frequently_atTop.mp (hres m) N
  let n := k*(2*m)
  have hnN : N ≤ n := hk.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hw : (W n).1 ≤ Real.exp B ∧ (W n).2 ≤ Real.exp B := by
    apply coordinates_le_exp_of_lindleyPotential_le ha
    simpa only [Nat.add_sub_of_le hnN] using hBound (n-N)
  have hz : W (n+m+m) = (0,0) := reflectedWalk_eq_zero_of_resetBlock hr.le hmL hw hBlock
  refine hn ⟨n+m+m, by omega,?_⟩
  change V (W (n+m+m)) ≤ R
  rw [hz]
  simpa [V,lindleyPotential,lindleyRadius,pairSqLength] using hR

/-- Almost-sure recurrence under a nonpositive radial drift and a finite
reset protocol. The protocol allows the driving law to be supported on axes. -/
theorem ae_reflectedWalk_recurrent_of_radial_drift {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ × ℝ}
    (hm : ∀ n, Measurable (Z n)) (hZ : ∀ n, MemLp (Z n) 2 μ) (hi : iIndepFun Z μ)
    (hid : ∀ n, IdentDistrib (Z n) (Z 0) μ μ)
    {a R r : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R) (hr : 0 < r)
    (hpH : 0 < μ ((Z 0) ⁻¹' horizontalResetCone r))
    (hpV : 0 < μ ((Z 0) ⁻¹' verticalResetCone r))
    (hDrift : ∀ n w, R < lindleyPotential a w →
      (∫ ω, lindleyPotential a (reflectedNoiseStep w (Z n ω)) ∂μ) ≤ lindleyPotential a w) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, reflectedWalk (fun j => Z j ω) n = (0,0) := by
  let W := fun (n : ℕ) ω => reflectedWalk (fun j => Z j ω) n
  let D := {w | lindleyPotential a w ≤ R}
  have hD : MeasurableSet D := measurableSet_le (measurable_lindleyPotential a) measurable_const
  obtain ⟨m,_,hL⟩ := exists_reset_block_length hr (Real.exp R)
  let p := μ {ω | (fun j => Z j ω) ∈ reflectedResetBlock r m}
  have hp : 0 < p := iid_reflectedResetBlock_positive hi hid hpH hpV m
  let E := fun n => {ω | W n ω ∈ D}
  let F := fun n => {ω | W n ω = (0,0)}
  have hFreq : ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, ω ∈ E n :=
    ae_frequent_low_lindleyPotential hm hZ hi hid ha hR hr hpH hpV hDrift
  have hDiv : ∑' n, μ (E n) = ⊤ := by
    by_contra hf
    obtain ⟨ω,hw,hb⟩ := (hFreq.and (ae_eventually_notMem hf)).exists
    exact hw hb
  have hStep (n : ℕ) : μ (E n)*p ≤ μ (F (n+m+m)) :=
    iid_reflectedWalk_resetBlock_bound hm hi hid hr.le hL hD
      (fun w hw => coordinates_le_exp_of_lindleyPotential_le ha hw)
  apply ae_reflectedWalk_recurrent_of_divergent_returns hm hi hid
  change ∑' n, μ (F n) = ⊤
  apply top_unique
  calc
    ⊤ = (∑' n, μ (E n))*p := by rw [hDiv,ENNReal.top_mul hp.ne']
    _ = ∑' n, μ (E n)*p := ENNReal.tsum_mul_right.symm
    _ ≤ ∑' n, μ (F (n+m+m)) := ENNReal.tsum_le_tsum hStep
    _ ≤ ∑' n, μ (F n) := ENNReal.tsum_comp_le_tsum_of_injective (by intro i j h; change i+m+m=j+m+m at h; omega) _

end KacLimitSet2611

