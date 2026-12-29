import KacLimitSet2611.KacOriginJetMinRate
import KacLimitSet2611.KacOriginGeometricBands

/-! Concentration of a logarithmic jet on a band, with its rate depending
on both the geometric index and the selected number of roots. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace KacLimitSet2611

set_option maxHeartbeats 700000 in
theorem exists_kacOriginLogJet_geometric_min_rate
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a a₁ b η γ r₀ p g : ℝ} (ha₁ : 0 < a₁) (ha : a≤a₁)
    (hγ : 0 < γ) (hη : 0 < η) (hηb : η < b-a₁)
    (hbase : 1≤16*Real.exp 1*b/η)
    (hexp : η*Real.log (16*Real.exp 1*b/η)+9*η^2/a₁≤γ/2)
    (hr₀ : 0 < r₀) (hp : 0 < p) (hp₁ : p≤1) (hg : 1 < g)
    :
    ∃ c > 0, ∃ R : ℕ, ∃ H ≥ 1, ∀ {ξ : ℕ → Ω → ℝ}, iIndepFun ξ μ → (∀ i,Measurable (ξ i)) →
      (∀ i z, (μ.map (ξ i)).real (Icc (z-r₀) (z+r₀))≤1-p) → ∀ (r : ℕ) (h : ℝ), R ≤ r → H ≤ h →
      let t := originBandParameter g r
      let F := kacOriginJetSupport t a b h
      ∀ (D : Finset ℕ), F⊆D → ∀ z : Fin ⌊η*h⌋₊ → ℝ,
        μ.real {ω | ∀ j, |kacNormalizedLogJet t ⌈a₁*h⌉₊ F D (fun i => ξ i ω) j-z j|
          ≤ Real.exp (-γ*h)} ≤ Real.exp (-(c*h*min (r:ℝ) h)) := by
  have hb : 0 < b := by linarith only [ha₁,hη,hηb]
  obtain ⟨c,hc,B,_,H₀,hH₀,hCR⟩ := exists_origin_smallBox_minRate hη hb hγ hr₀ hp hg
  obtain ⟨J,hJ⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hg).eventually (eventually_ge_atTop (8:ℝ)))
  let R := max J ⌈B⌉₊
  let H := max H₀ (max (4/η) (3/(b-a₁-η)))
  have hHH : H₀≤H := le_max_left _ _
  refine ⟨c,hc,R,H,hH₀.trans hHH,?_⟩
  intro ξ hξ hm hν r h hr hh t F D hD z
  have ht := originBandParameter_pos (zero_lt_one.trans hg) r
  have ht' : t≤1/8 := by
    change (g^r)⁻¹≤_
    simpa only [one_div] using
      (inv_le_inv₀ (pow_pos (zero_lt_one.trans hg) _) (by norm_num : 0<(8:ℝ))).mpr
        (hJ r ((le_max_left J _).trans hr))
  have hηh : 4≤η*h := by
    have hx := (div_le_iff₀ hη).mp ((le_max_left _ _).trans ((le_max_right H₀ _).trans hh))
    simpa only [mul_comm] using hx
  have hG : a₁*h+η*h+2 < b*h := by
    have hx := (div_le_iff₀ (sub_pos.mpr hηb)).mp
      ((le_max_right _ _).trans ((le_max_right H₀ _).trans hh))
    nlinarith only [hx]
  have hB : B ≤ (r:ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr ((le_max_right J _).trans hr))
  exact (measureReal_kacOriginLogJet_box_le hξ hm hr₀ hp hp₁ hν ht ht'
    (hH₀.trans (hHH.trans hh)) ha₁ ha hη hηh hG hbase hexp D hD z).trans
      (hCR r h hB (hHH.trans hh))

end KacLimitSet2611

