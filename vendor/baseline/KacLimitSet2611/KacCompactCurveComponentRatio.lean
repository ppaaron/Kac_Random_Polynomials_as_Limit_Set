import KacLimitSet2611.KacRealCompactCurveLimits

/-! The compact-model component count divided by the numerical
denominator in the manuscript tends to zero. Identifying that
denominator with the genus plus one is a separate algebraic result. -/
open Filter MeasureTheory Polynomial Set
open scoped Topology

namespace KacLimitSet2611

noncomputable def kacCompactComponentRatio (ξ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((connectedComponentsOfSet (univ : Set (RealHyperellipticTwoChartSpace (kacPolynomial ξ n)))).ncard:ℝ)/
    (((n-1)/2+1:ℕ):ℝ)

theorem kacCompactComponentRatio_tendsto_zero_of_eventually_separable
    {ξ : ℕ → ℝ}
    (hI : HasKacLimitInterval (normalizedRootCount ξ univ) (1/Real.pi) (1/Real.pi+kacCriticalLevel))
    (hp : ∀ᶠ n in atTop, (kacPolynomial ξ n).Separable) :
    Tendsto (kacCompactComponentRatio ξ) atTop (𝓝 0) := by
  let f := normalizedRootCount ξ univ
  have hc : 0<(1:ℝ)/Real.pi := one_div_pos.mpr Real.pi_pos
  have hB₀ : IsBoundedUnder (· ≥ ·) atTop f := by
    refine ⟨0,?_⟩
    change ∀ᶠ n : ℕ in atTop, 0≤f n
    exact Eventually.of_forall (normalizedRootCount_nonneg ξ univ)
  have hPos : ∀ᶠ n in atTop, 0<f n :=
    eventually_lt_of_lt_liminf (hI.1 ▸ hc) hB₀
  obtain ⟨B,hB⟩ := isBoundedUnder_le_of_real_limsup_ne_zero
    (hI.2.1.trans_ne (add_pos hc (hc.trans kacCriticalLevel_gt)).ne')
  change ∀ᶠ n : ℕ in atTop, f n≤B at hB
  let B₀ := max B 0
  have hlog : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have ht := ((hlog.comp tendsto_natCast_atTop_atTop).const_mul B₀).add
    ((tendsto_const_nhds (x:=(3:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  rw [mul_zero,zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · filter_upwards [hp,hPos,hB,eventually_ge_atTop 2] with n hsep hn hfb hn₂
    let p := kacPolynomial ξ n
    have hN : 0<p.roots.toFinset.card := by
      by_contra! h
      have he := Nat.eq_zero_of_le_zero h
      have hz : f n=0 := by
        unfold f normalizedRootCount
        change (realRootCount p univ:ℝ)/Real.log (n:ℝ)=0
        rw [realRootCount_univ,he,Nat.cast_zero,zero_div]
      exact hn.ne' hz
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hN
    have hRoot := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
    have hR : ∃ a, p.IsRoot a := ⟨x,hRoot⟩
    let Y := (connectedComponentsOfSet (univ : Set (RealHyperellipticTwoChartSpace p))).ncard
    let Z := (connectedComponentsOfSet (realAffineHyperellipticCurve p)).ncard
    have hCA : (Y:ℝ)≤Z := by exact_mod_cast (realHyperellipticCompactComponentCount_compare_affine hsep hR).1
    have hAff := (abs_le.mp (realAffineHyperelliptic_connectedComponentCount_half_error hsep hR)).2
    change (Z:ℝ)-(realRootCount p univ:ℝ)/2≤3/2 at hAff
    have hLp : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
    have hRootLe : (realRootCount p univ:ℝ)≤B₀*Real.log (n:ℝ) :=
      (div_le_iff₀ hLp).mp (hfb.trans (le_max_left _ _))
    have hY : (Y:ℝ)≤B₀/2*Real.log (n:ℝ)+3/2 := by linarith only [hCA,hAff,hRootLe]
    let d := (((n-1)/2+1:ℕ):ℝ)
    have hD : (n:ℝ)/2≤d := by
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      have h := (show n≤2*((n-1)/2+1) by omega)
      have hh : (n:ℝ)≤(2:ℝ)*d := by
        unfold d
        exact_mod_cast h
      simpa only [mul_comm d] using hh
    have hNpos : 0<(n:ℝ)/2 := by positivity
    change (Y:ℝ)/d≤B₀*(Real.log (n:ℝ)/(n:ℝ))+3/(n:ℝ)
    calc
      _ ≤ (B₀/2*Real.log (n:ℝ)+3/2)/d := div_le_div_of_nonneg_right hY (hNpos.le.trans hD)
      _ ≤ (B₀/2*Real.log (n:ℝ)+3/2)/((n:ℝ)/2) :=
        div_le_div_of_nonneg_left ((Nat.cast_nonneg Y).trans hY) hNpos hD
      _ = _ := by ring

end KacLimitSet2611
