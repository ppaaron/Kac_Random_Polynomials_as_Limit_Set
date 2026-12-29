import KacLimitSet2611.KacOriginJetRate

/-! The determinant-block estimate has an exponential rate proportional
to the smaller of the band index and the jet height. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace KacLimitSet2611

theorem sqrt_inv_pow_eq_originRate {g : ℝ} (hg : 0 < g) (r : ℕ) :
    Real.sqrt ((g^r)⁻¹)=Real.exp (-(Real.log g)*(r:ℝ)/2) := by
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (inv_pos.mpr (pow_pos hg _)),
    Real.log_inv,Real.log_pow]
  apply congrArg Real.exp
  ring

theorem exists_origin_smallBox_minRate
    {η b γ r₀ p g : ℝ} (hη : 0 < η) (hb : 0 < b) (hγ : 0 < γ) (hr₀ : 0 < r₀)
    (hp : 0 < p) (hg : 1 < g) :
    ∃ c > 0, ∃ R ≥ 1, ∃ H ≥ 1, ∀ (r : ℕ) (h : ℝ), R≤(r:ℝ) → H ≤ h →
      Real.exp (1/2)*
        ((40/((1-Real.exp (-(1/4:ℝ)))*Real.sqrt p))*
          (Real.sqrt ((g^r)⁻¹)+((Real.sqrt (η*h)*Real.sqrt (η*(b+1)))*h*Real.exp (-γ*h/2))/r₀))^⌊η*h⌋₊
      ≤ Real.exp (-(c*h*min (r:ℝ) h)) := by
  let C := 40/((1-Real.exp (-(1/4:ℝ)))*Real.sqrt p)
  have hd : 0 < 1-Real.exp (-(1/4:ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hC : 0 < C := by unfold C; positivity
  let D := min (Real.log g/2) (γ/4)
  have hLg : 0 < Real.log g := Real.log_pos hg
  have hD : 0 < D := lt_min (by positivity) (by positivity)
  let c := D*η/8
  have hc : 0 < c := by unfold c; positivity
  let B := max 1 (max (2*Real.log (2*C)/D) (1/(2*c)))
  have hB : 1≤B := le_max_left _ _
  have hlim := tendsto_originJetRateCorrection (η:=η) (C:=b+1) (r:=r₀)
    (γ:=γ/2) (by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hlim.eventually
    (eventually_le_nhds (show (0:ℝ)<1 by norm_num)))
  let H := max B (max M (4/η))
  have hBH : B ≤ H := le_max_left _ _
  refine ⟨c,hc,B,hB,H,hB.trans hBH,?_⟩
  intro r h hr hh
  let m := min (r:ℝ) h
  let d := ⌊η*h⌋₊
  let W := ((Real.sqrt (η*h)*Real.sqrt (η*(b+1)))*h*Real.exp (-γ*h/2))/r₀
  have hBm : B ≤ m := le_min hr (hBH.trans hh)
  have hm : 0 < m := zero_lt_one.trans_le (hB.trans hBm)
  have hh₁ : 1≤h := hB.trans (hBH.trans hh)
  have hh₀ : 0 < h := zero_lt_one.trans_le hh₁
  have hηh : 4≤η*h := by
    have h := (div_le_iff₀ hη).mp ((le_max_right M _).trans ((le_max_right B _).trans hh))
    simpa only [mul_comm] using h
  have hdm : η*h/2≤(d:ℝ) := by
    have hFloor := Nat.lt_floor_add_one (η*h)
    change η*h < (d:ℝ)+1 at hFloor
    linarith only [hFloor,hηh]
  have hM' : M ≤ h := (le_max_left _ _).trans ((le_max_right B _).trans hh)
  have hW : W≤Real.exp (-(γ/4)*h) := by
    have he := mul_le_mul_of_nonneg_right (hM h hM') (Real.exp_pos (-(γ/4)*h)).le
    have hEq : W =
        ((Real.sqrt (η*h)*Real.sqrt (η*(b+1)))*h*Real.exp (-(γ/2)*h/2))/r₀ *
          Real.exp (-(γ/4)*h) := by
      unfold W
      rw [show -(γ/2)*h/2 = -(γ/4)*h by ring]
      rw [show -γ*h/2 = -(γ/4)*h + -(γ/4)*h by ring,Real.exp_add]
      ring
    rw [hEq]
    simpa only [one_mul] using he
  have hG : Real.sqrt ((g^r)⁻¹)≤Real.exp (-D*m) := by
    rw [sqrt_inv_pow_eq_originRate (zero_lt_one.trans hg)]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul (min_le_left (Real.log g/2) (γ/4)) (min_le_left (r:ℝ) h)
      hm.le (by positivity : 0≤Real.log g/2)
    linarith only [hh]
  have hW' : W≤Real.exp (-D*m) := by
    apply hW.trans
    apply Real.exp_le_exp.mpr
    have h : D*m≤(γ/4)*h :=
      mul_le_mul (min_le_right (Real.log g/2) (γ/4)) (min_le_right (r:ℝ) h) hm.le (by positivity)
    simpa only [neg_mul] using neg_le_neg h
  have hCC : 2*C≤Real.exp ((D/2)*m) := by
    rw [←Real.exp_log (by positivity : 0 < 2*C)]
    apply Real.exp_le_exp.mpr
    have h := (div_le_iff₀ hD).mp ((le_max_left _ _).trans ((le_max_right (1:ℝ) _).trans hBm))
    nlinarith only [h]
  have hBase : C*(Real.sqrt ((g^r)⁻¹)+W)≤Real.exp (-(D/2)*m) := by
    calc
      _ ≤ C*(Real.exp (-D*m)+Real.exp (-D*m)) :=
        mul_le_mul_of_nonneg_left (add_le_add hG hW') hC.le
      _ = (2*C)*Real.exp (-D*m) := by ring
      _ ≤ Real.exp ((D/2)*m)*Real.exp (-D*m) :=
        mul_le_mul_of_nonneg_right hCC (Real.exp_pos _).le
      _ = _ := by rw [←Real.exp_add]; apply congrArg Real.exp; ring
  have hHalf : 1/2≤c*h*m := by
    have h₁ : 1/(2*c) ≤ m := (le_max_right _ _).trans ((le_max_right (1:ℝ) _).trans hBm)
    have h₂ := (div_le_iff₀ (by positivity : 0 < 2*c)).mp h₁
    have h₃ := mul_le_mul_of_nonneg_right hh₁ (mul_nonneg hc.le hm.le)
    nlinarith only [h₂,h₃]
  have hBig : (2*c)*h*m≤((D/2)*m)*(d:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hdm (show 0≤(D/2)*m by positivity)
    unfold c
    nlinarith only [h]
  change Real.exp (1/2)*(C*(Real.sqrt ((g^r)⁻¹)+W))^d ≤ _
  calc
    _ ≤ Real.exp (1/2)*(Real.exp (-(D/2)*m))^d := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply pow_le_pow_left₀ _ hBase
      unfold W
      positivity
    _ = Real.exp (1/2-((D/2)*m)*(d:ℝ)) := by
      rw [←Real.exp_nat_mul,←Real.exp_add]
      apply congrArg Real.exp
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      nlinarith only [hBig,hHalf]

end KacLimitSet2611

