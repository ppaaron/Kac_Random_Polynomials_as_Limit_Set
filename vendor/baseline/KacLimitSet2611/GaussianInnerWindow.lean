import KacLimitSet2611.GaussianBilateralLimsupUpper

/-! Removing any inner interval of length o(log n) costs o(log n)
zeros almost surely in the common Gaussian degree family. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace KacLimitSet2611

theorem gaussianDegreeIntervalZeroCount_le_exterior_add_inner (n : ℤ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (ω : ℤ → ℝ) :
    gaussianDegreeIntervalZeroCount n (-b) b ω ≤ gaussianDegreeExteriorZeroCount n a b ω+
      gaussianDegreeIntervalZeroCount n (-a) a ω := by
  let X := {t | t ∈ Icc (-b) (-a) ∪ Icc a b ∧ gaussianDegreeProcess n t ω = 0}
  let Y := {t | t ∈ Icc (-a) a ∧ gaussianDegreeProcess n t ω = 0}
  let Z := {t | t ∈ Icc (-b) b ∧ gaussianDegreeProcess n t ω = 0}
  have hZ : Z.Finite := gaussianIntervalZeroCount_finite (-b) b (gaussianBackwardCoefficients n ω)
  have hX : X ⊆ Z := by
    intro t ht
    rcases ht.1 with hl | hr
    · exact ⟨⟨hl.1,by linarith [hl.2]⟩,ht.2⟩
    · exact ⟨⟨by linarith [hr.1],hr.2⟩,ht.2⟩
  have hY : Y ⊆ Z := fun _ ht => ⟨⟨(neg_le_neg hab).trans ht.1.1,ht.1.2.trans hab⟩,ht.2⟩
  have hcover : Z ⊆ X ∪ Y := by
    intro t ht
    by_cases hna : t ≤ -a
    · exact Or.inl ⟨Or.inl ⟨ht.1.1,hna⟩,ht.2⟩
    by_cases hpa : a ≤ t
    · exact Or.inl ⟨Or.inr ⟨hpa,ht.1.2⟩,ht.2⟩
    · exact Or.inr ⟨⟨(lt_of_not_ge hna).le,(lt_of_not_ge hpa).le⟩,ht.2⟩
  exact (Set.ncard_le_ncard hcover (hZ.subset (union_subset hX hY))).trans
    (Set.ncard_union_le X Y)

private theorem gaussianDegreeCentral_eventually_below {a : ℕ → ℝ}
    (ha : Tendsto (fun n => a n/Real.log n) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂gaussianBilateralMeasure, ∀ᶠ n : ℕ in atTop,
      (gaussianDegreeIntervalZeroCount n (-a n) (a n) ω : ℝ)/Real.log n < ε := by
  let θ := 4/ε
  let M := 1+|kacPressure θ|
  let δ := (2*M)⁻¹
  let b (n : ℕ) := δ*Real.log n
  let N (n : ℕ) (ω : ℤ → ℝ) := (gaussianDegreeIntervalZeroCount n (-b n) (b n) ω : ℝ)
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hM : 0 < M := by dsimp only [M]; positivity
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hL : Tendsto (fun n => 2*b n) atTop atTop := by
    simpa only [b,mul_assoc] using
      (tendsto_log_nat_atTop.const_mul_atTop (mul_pos (by norm_num : (0:ℝ)<2) hδ))
  let C := endpointDeterminantConstant ((1-Real.exp θ)/2)
  have hpressure := gaussianZeroCount_eventually_cgf_upper_of_polynomial_envelope θ C
    (endpointDeterminantConstant_pos _) 4 ((eventually_gt_atTop 0).mono (fun L hL =>
      gaussianZeroCount_mgf_sq_le_Fredholm_polynomial hL hθ.le)) 1 zero_lt_one
  have hbound : ∀ᶠ n : ℕ in atTop, cgf (N n) gaussianBilateralMeasure θ ≤
      1*Real.log n+0 := by
    filter_upwards [hL.eventually hpressure,hL.eventually (eventually_gt_atTop 0),eventually_ge_atTop 2]
      with n hp hlen htwo
    have hwin : -b n < b n := by linarith
    have hl : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have h := gaussianDegreeIntervalZeroCount_identDistrib_length n hwin
    have he : b n - -b n = 2*b n := by ring
    have hc : cgf (N n) gaussianBilateralMeasure θ =
        cgf (gaussianZeroCount (2*b n)) gaussianCoefficientMeasure θ := by
      dsimp only [N,cgf]
      rw [mgf_congr_identDistrib h,he]
    rw [hc,one_mul,add_zero]
    have hle : kacPressure θ+1 ≤ M := by dsimp only [M]; linarith [le_abs_self (kacPressure θ)]
    calc
      _ ≤ (kacPressure θ+1)*(2*b n) := ((div_lt_iff₀ hlen).mp hp).le
      _ ≤ M*(2*b n) := mul_le_mul_of_nonneg_right hle hlen.le
      _ = _ := by dsimp only [b,δ]; field_simp [hM.ne']
  have hI : ∀ᶠ n : ℕ in atTop, Integrable (fun ω => Real.exp (θ*N n ω)) gaussianBilateralMeasure :=
    (hL.eventually (eventually_gt_atTop 0)).mono (fun n hn =>
      integrable_exp_gaussianDegreeIntervalZeroCount n (by linarith : -b n < b n) θ)
  have hgap : 1 < ε*θ-1 := by
    rw [show ε*θ = 4 by dsimp only [θ]; field_simp]
    norm_num
  have hevent := ae_eventually_lt_of_cgf_log_bound hθ.le hgap hI hbound
  filter_upwards [hevent] with ω hω
  filter_upwards [hω, (tendsto_order.mp ha).2 δ hδ, eventually_ge_atTop 2] with n hn hn' htwo
  have hl : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hab : a n ≤ b n := ((div_lt_iff₀ hl).mp hn').le
  have hcount : (gaussianDegreeIntervalZeroCount n (-a n) (a n) ω : ℝ) ≤ N n ω := by
    change (gaussianIntervalZeroCount (-a n) (a n) (gaussianBackwardCoefficients n ω):ℝ) ≤
      (gaussianIntervalZeroCount (-b n) (b n) (gaussianBackwardCoefficients n ω):ℝ)
    exact_mod_cast gaussianIntervalZeroCount_mono (neg_le_neg hab) hab (gaussianBackwardCoefficients n ω)
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right hcount hl.le) hn

theorem ae_gaussianDegreeInner_count_div_log_tendsto_zero {a : ℕ → ℝ}
    (ha : Tendsto (fun n => a n/Real.log n) atTop (𝓝 0)) :
    ∀ᵐ ω ∂gaussianBilateralMeasure,
      Tendsto (fun n : ℕ => (gaussianDegreeIntervalZeroCount n (-a n) (a n) ω : ℝ)/Real.log n)
        atTop (𝓝 0) := by
  let ε (k : ℕ) := 1/((k:ℝ)+1)
  have hp (k : ℕ) : 0 < ε k := by dsimp only [ε]; positivity
  have h := ae_all_iff.mpr (fun k => gaussianDegreeCentral_eventually_below ha (ε k) (hp k))
  filter_upwards [h] with ω hω
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro y hy
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hy.trans_le (div_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn)))
  · intro y hy
    have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨k,hk⟩ := ((tendsto_order.mp he).2 y hy).exists
    exact (hω k).mono (fun _ h => h.trans hk)

end KacLimitSet2611
