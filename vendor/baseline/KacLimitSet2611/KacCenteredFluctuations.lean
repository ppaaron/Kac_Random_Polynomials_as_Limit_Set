import KacLimitSet2611.KacExpectedRootCount

/-! Section 5.1 for any deterministic center with first-order value
2/π. The same theorem applies to the mean once its asymptotic is known. -/
open Filter MeasureTheory Set
open scoped Topology

namespace KacLimitSet2611

theorem iidKac_ae_centered_fluctuations_of_center_limit
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hExp : HasAbsoluteExponentialMoment ν) (hmean : (∫ x : ℝ,x ∂ν)=0)
    (hsq : (∫ x : ℝ,x^2 ∂ν)=1)
    (m : ℕ → ℝ) (hm : Tendsto (fun n : ℕ => m n/Real.log (n:ℝ)) atTop (𝓝 (2/Real.pi))) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      {a | MapClusterPt a atTop (fun n => (kacRealRootCount ξ n-m n)/Real.log (n:ℝ))} =
        Icc (-(1/Real.pi)) (kacCriticalLevel-1/Real.pi) ∧
      {a | MapClusterPt a atTop (fun n => kacRealRootCount ξ n/m n)} =
        Icc (1/2) (Real.pi*(1/Real.pi+kacCriticalLevel)/2) ∧
      ∀ r : ℕ → ℝ, (∀ᶠ n in atTop,0<r n) →
        Tendsto (fun n : ℕ => r n/Real.log (n:ℝ)) atTop (𝓝 0) →
        (∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun n => (kacRealRootCount ξ (φ n)-m (φ n))/r (φ n)) atTop atBot) ∧
        (∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun n => (kacRealRootCount ξ (φ n)-m (φ n))/r (φ n)) atTop atTop) := by
  let c := (2:ℝ)/Real.pi
  have hc : 0<c := div_pos (by norm_num) Real.pi_pos
  have hlog : ∀ᶠ n : ℕ in atTop, 0<Real.log (n:ℝ) :=
    tendsto_log_natCast_atTop.eventually (eventually_gt_atTop (0:ℝ))
  filter_upwards [iidKac_theorem_one_two hExp hmean hsq] with ξ hξ
  let f := normalizedRootCount ξ univ
  let d (n : ℕ) := m n/Real.log (n:ℝ)
  have hSub (n : ℕ) : (kacRealRootCount ξ n-m n)/Real.log (n:ℝ)=f n-d n :=
    sub_div _ _ _
  have hDiv : (fun n => kacRealRootCount ξ n/m n)=ᶠ[atTop](fun n => f n/d n) := by
    filter_upwards [hlog,hm.eventually_ne hc.ne'] with n hn hd
    have hm₀ : m n≠0 := fun h => hd (by simp [h])
    change _ = (kacRealRootCount ξ n/Real.log (n:ℝ))/(m n/Real.log (n:ℝ))
    field_simp [hn.ne',hm₀]
  obtain ⟨hS,hD⟩ := limit_sets_sub_and_div_of_hasKacLimitInterval hξ.1 hc hm
  have hC₁ : (1:ℝ)/Real.pi-c= -(1/Real.pi) := by unfold c; ring
  have hC₂ : (1:ℝ)/Real.pi+kacCriticalLevel-c=kacCriticalLevel-1/Real.pi := by unfold c; ring
  have hL₁ : (1:ℝ)/Real.pi/c=1/2 := by unfold c; field_simp [Real.pi_pos.ne']
  have hL₂ : (1/Real.pi+kacCriticalLevel)/c=Real.pi*(1/Real.pi+kacCriticalLevel)/2 := by
    unfold c
    field_simp [Real.pi_pos.ne']
  refine ⟨?_,?_,?_⟩
  · simpa only [hSub,hC₁,hC₂] using hS
  · have he (a : ℝ) : MapClusterPt a atTop (fun n => kacRealRootCount ξ n/m n) ↔
        MapClusterPt a atTop (fun n => f n/d n) := by
      unfold MapClusterPt
      rw [Filter.map_congr hDiv]
    exact (Set.ext he).trans (hD.trans (by rw [hL₁,hL₂]))
  · intro r hr₀ hr
    let ρ (n : ℕ) := r n/Real.log (n:ℝ)
    have hpos : ∀ᶠ n in atTop,0<ρ n := by
      filter_upwards [hr₀,hlog] with n hn hLn
      exact div_pos hn hLn
    have h₀ : (1:ℝ)/Real.pi<c := by
      unfold c
      exact div_lt_div_of_pos_right (by norm_num) Real.pi_pos
    have h₁ : c<1/Real.pi+kacCriticalLevel := by
      unfold c
      rw [show (2:ℝ)/Real.pi=1/Real.pi+1/Real.pi by ring]
      exact add_lt_add_right kacCriticalLevel_gt _
    have he : (fun n => (f n-d n)/ρ n)=ᶠ[atTop](fun n => (kacRealRootCount ξ n-m n)/r n) := by
      filter_upwards [hlog,hr₀] with n hn hrn
      change (kacRealRootCount ξ n/Real.log (n:ℝ)-m n/Real.log (n:ℝ))/
        (r n/Real.log (n:ℝ))=_
      field_simp [hn.ne',hrn.ne']
    obtain ⟨⟨φ,hφ,hF⟩,⟨ψ,hψ,hG⟩⟩ :=
      deviations_of_sublog_scale_of_hasKacLimitInterval hξ.1 h₀ h₁ hm hr hpos
    exact ⟨⟨φ,hφ,hF.congr' (he.comp_tendsto hφ.tendsto_atTop)⟩,
      ⟨ψ,hψ,hG.congr' (he.comp_tendsto hψ.tendsto_atTop)⟩⟩

end KacLimitSet2611
