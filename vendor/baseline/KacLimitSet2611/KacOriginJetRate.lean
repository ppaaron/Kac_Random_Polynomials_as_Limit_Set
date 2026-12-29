import KacLimitSet2611.KacOriginJetProbability
import Mathlib

/-! The lattice box estimate yields any fixed exponential rate after the
dimension fraction is fixed and the radius and height reach their ranges. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace KacLimitSet2611

theorem exists_kacOriginLogJet_dimension_fraction
    {a₁ b γ : ℝ} (ha₁ : 0 < a₁) (hab : a₁ < b) (hγ : 0 < γ) :
    ∃ η > 0, η < b-a₁ ∧
      1 ≤ 16*Real.exp 1*b/η ∧
      η*Real.log (16*Real.exp 1*b/η)+9*η^2/a₁ ≤ γ/2 := by
  have hb : 0 < b := ha₁.trans hab
  let C := 16*Real.exp 1*b
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨η,hη,hMax,hExp⟩ := exists_fraction_with_log_and_square_loss_le
    (C:=C) (K:=9/a₁) (γ:=γ/2) (ηmax:=min C ((b-a₁)/2)) hC (by positivity)
      (lt_min hC (by linarith))
  have hηb := hMax.trans (min_le_right C ((b-a₁)/2))
  refine ⟨η,hη,by linarith only [hηb,hab],?_,?_⟩
  · apply (le_div_iff₀ hη).mpr
    simpa only [one_mul] using hMax.trans (min_le_left _ _)
  · simpa only [C,div_mul_eq_mul_div,mul_comm (η^2) 9] using hExp

theorem tendsto_originJetRateCorrection {η C γ r : ℝ} (hγ : 0 < γ) :
    Tendsto (fun h : ℝ => ((Real.sqrt (η*h)*Real.sqrt (η*C))*h*Real.exp (-γ*h/2))/r)
      atTop (𝓝 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3/2) (γ/2) (by positivity)
  let A := Real.sqrt η*Real.sqrt (η*C)/r
  have hA : Tendsto (fun u : ℝ => A*(u^(3/2:ℝ)*Real.exp (-(γ/2)*u))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul h
  refine hA.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with h hh
  rw [Real.sqrt_mul' η hh]
  have he : h^(3/2:ℝ)=h^(1/2:ℝ)*h := by
    rcases eq_or_lt_of_le hh with rfl | h₀
    · simp [Real.zero_rpow (by norm_num : (3/2:ℝ)≠0)]
    · rw [show (3/2:ℝ)=1/2+1 by norm_num,Real.rpow_add h₀,Real.rpow_one]
  rw [he,show -(γ/2)*h= -γ*h/2 by ring]
  rw [←Real.sqrt_eq_rpow]
  unfold A
  ring

set_option maxHeartbeats 600000 in
theorem exists_kacOriginLogJet_box_exponential_rate
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ μ) (hξm : ∀ i,Measurable (ξ i))
    {a a₁ b γ η r p : ℝ} (ha₁ : 0 < a₁) (ha : a ≤ a₁)
    (hγ : 0 < γ) (hη : 0 < η) (hηb : η < b-a₁)
    (hbase : 1 ≤ 16*Real.exp 1*b/η)
    (hexp : η*Real.log (16*Real.exp 1*b/η)+9*η^2/a₁ ≤ γ/2)
    (hr : 0 < r) (hp : 0 < p) (hp₁ : p ≤ 1)
    (hν : ∀ i z, (μ.map (ξ i)).real (Icc (z-r) (z+r)) ≤ 1-p)
    {L : ℝ} (hL : 0 < L) :
    ∃ T > 0, ∃ H ≥ 1, ∀ t h : ℝ, 0 < t → t ≤ T → H ≤ h →
      ∀ (D : Finset ℕ), kacOriginJetSupport t a b h ⊆ D →
      ∀ z : Fin ⌊η*h⌋₊ → ℝ,
        μ.real {ω | ∀ j, |kacNormalizedLogJet t ⌈a₁*h⌉₊
          (kacOriginJetSupport t a b h) D (fun i => ξ i ω) j-z j| ≤ Real.exp (-γ*h)}
          ≤ Real.exp (-(L*h)) := by
  let C := 40/((1-Real.exp (-(1/4:ℝ)))*Real.sqrt p)
  have hden : 0 < 1-Real.exp (-(1/4:ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hC : 0 < C := by unfold C; positivity
  let K := 2*(L+1)/η
  have hK : 0 < K := by unfold K; positivity
  let e := Real.exp (-K)/(2*C)
  have he : 0 < e := by unfold e; positivity
  let T := min (1/8) (e^2)
  have hT : 0 < T := lt_min (by norm_num) (sq_pos_of_pos he)
  have hevent := (tendsto_originJetRateCorrection (η:=η) (C:=b+1) (r:=r) hγ).eventually
    (eventually_lt_nhds he)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hevent
  let H := max M (max 1 (max (4/η) (3/(b-a₁-η))))
  have hG : 0 < b-a₁-η := sub_pos.mpr hηb
  have hH : 1 ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨T,hT,H,hH,?_⟩
  intro t h ht htT hHh D hD z
  have hh : 1 ≤ h := hH.trans hHh
  have hh₀ : 0 < h := zero_lt_one.trans_le hh
  have ht₁ : t ≤ 1/8 := htT.trans (min_le_left _ _)
  have hhη : 4 ≤ η*h := by
    have hs : 4/η ≤ h := (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hHh))
    have h' := (div_le_iff₀ hη).mp hs
    simpa only [mul_comm] using h'
  have hgeo : a₁*h+η*h+2 < b*h := by
    have hh' : 3/(b-a₁-η) ≤ h := (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hHh))
    have hs := (div_le_iff₀ hG).mp hh'
    nlinarith only [hs]
  have hprob := measureReal_kacOriginLogJet_box_le hξ hξm hr hp hp₁ hν ht ht₁ hh
    ha₁ ha hη hhη hgeo hbase hexp D hD z
  refine hprob.trans ?_
  have htS : Real.sqrt t ≤ e := by
    have hs := Real.sqrt_le_sqrt (htT.trans (min_le_right _ _))
    simpa only [Real.sqrt_sq he.le] using hs
  have hHsmall := (hM h ((le_max_left _ _).trans hHh)).le
  let w := ((Real.sqrt (η*h)*Real.sqrt (η*(b+1)))*h*Real.exp (-γ*h/2))/r
  have hw : 0≤w := by unfold w; positivity
  have hBase : C*(Real.sqrt t+w) ≤ Real.exp (-K) := by
    calc
      _ ≤ C*(e+e) := mul_le_mul_of_nonneg_left (add_le_add htS hHsmall) hC.le
      _ = _ := by unfold e; field_simp [hC.ne']; ring
  let d := ⌊η*h⌋₊
  have hd : η*h/2 ≤ (d:ℝ) := by
    have hF := Nat.lt_floor_add_one (η*h)
    change η*h < (d:ℝ)+1 at hF
    linarith only [hF,hhη]
  have hF : K*(η*h/2)=(L+1)*h := by unfold K; field_simp [hη.ne']
  have hineq : (L+1)*h ≤ K*(d:ℝ) := hF ▸ mul_le_mul_of_nonneg_left hd hK.le
  change Real.exp (1/2)*(C*(Real.sqrt t+w))^d ≤ _
  calc
    _ ≤ Real.exp (1/2)*(Real.exp (-K))^d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hBase d) (Real.exp_pos _).le
    _ = Real.exp (1/2-(d:ℝ)*K) := by rw [←Real.exp_nat_mul,←Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hh,hineq])

end KacLimitSet2611

