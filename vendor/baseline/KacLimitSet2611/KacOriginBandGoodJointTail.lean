import KacLimitSet2611.KacOriginBandJointTailTransfer
import KacLimitSet2611.KacOriginWindowChargeBudget
import KacLimitSet2611.KacOriginBandJetRate
import KacLimitSet2611.KacOriginShortRootProbability

/-! Joint tail of the good-event root counts on any finite set of
geometric bands. A deterministic cutoff handles all upper coefficients. -/
open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped Topology BigOperators

namespace KacLimitSet2611

set_option maxHeartbeats 1200000 in
theorem exists_shortRootCount_good_joint_exponential_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a a₁ b r₀ p g L : ℝ} (ha₀ : 0 < a) (ha : a≤a₁) (hab : a₁ < b) (hb : b≤1/2)
    (hr₀ : 0 < r₀) (hp : 0 < p) (hp₁ : p≤1) (hL : 0 < L)
    (hg : 1 < g) (hg₁ : g ≤ 1+1/64)
    :
    ∃ R₀ : ℕ, ∃ H ≥ (1:ℝ), ∃ K > (0:ℝ), ∀ {ξ : ℕ → Ω → ℝ}, iIndepFun ξ μ → (∀ i,Measurable (ξ i)) →
      (∀ i z, (μ.map (ξ i)).real (Icc (z-r₀) (z+r₀))≤1-p) → ∀ (n : ℕ) (R : Finset ℕ) (h : ℕ → ℕ),
      (∀ r∈R, R₀ ≤ r) →
      (∀ r∈R, H+K*Real.log ((r:ℝ)+1)≤(h r:ℝ)) →
      (∀ r∈R, h r ≤ n ∧ originBandUpperIndex g r (h r:ℝ)≤n+1) →
      μ.real {ω | (∀ i≤n, |ξ i ω|≤(n:ℝ)+1) ∧ ∀ r∈R,
        (∀ i≤n, |ξ i ω|≤Real.exp (h r:ℝ)) ∧
        h r ≤ kacLogShortRootCount (fun i => ξ i ω) n (originBandParameter g r) ∧
        kacShortDerivativeGridGood (fun i => ξ i ω) n (h r) (originBandParameter g r)} ≤
      Real.exp (-(L*(∑ r∈R,(h r:ℝ)))) := by
  classical
  have ha₁ : 0 < a₁ := ha₀.trans_le ha
  have ha₁₆ : a < 16 := by linarith only [ha,hab,hb]
  have hg₀ : 0 < g := zero_lt_one.trans hg
  have hge : g≤Real.exp 1 := by linarith only [hg₁,Real.add_one_le_exp 1]
  obtain ⟨η,hη,hηb,hbase,hexp⟩ := exists_kacOriginLogJet_dimension_fraction ha₁ hab
    (show (0:ℝ)<1/8 by norm_num)
  obtain ⟨c,hc,R₁,H₁,hH₁,hRate⟩ := exists_kacOriginLogJet_geometric_min_rate (μ:=μ) ha₁ ha
    (show (0:ℝ)<1/8 by norm_num) hη hηb hbase hexp hr₀ hp hp₁ hg
  obtain ⟨B,_,H₂,_,K,hK,hCharge⟩ := exists_originWindowChargeBudget ha₀ ha₁₆ hg hc hL
  obtain ⟨H₃,hH₃,hCut⟩ := exists_originPrefixCutoff_tail hg hge
  obtain ⟨H₄,hRoot⟩ := exists_shortRootCount_subset_small_jet
  obtain ⟨R₂,hR₂⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hg).eventually (eventually_ge_atTop (2:ℝ)))
  let R₀ := max R₁ (max R₂ ⌈B⌉₊)
  let X := 3/(b-a₁-η)
  let H := max H₁ (max H₂ (max H₃ (max (H₄:ℝ) X)))
  have hT₁ : H₁ ≤ H := le_max_left _ _
  have hT₂ : H₂ ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hT₃ : H₃ ≤ H := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hT₄ : (H₄:ℝ) ≤ H := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hTX : X ≤ H := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨R₀,H,hH₁.trans hT₁,K,hK,?_⟩
  intro ξ hξ hm hν n R h hR hH hN
  let w (r : ℕ) := max (h r:ℝ) 1
  have hw₀ (r : ℕ) : 0 < w r := zero_lt_one.trans_le (le_max_right _ _)
  have hH' (r : ℕ) (hr : r∈R) : H ≤ (h r:ℝ) := by
    have hlog : 0≤Real.log ((r:ℝ)+1) := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
    exact (le_add_of_nonneg_right (mul_nonneg hK.le hlog)).trans (hH r hr)
  have hw (r : ℕ) (hr : r∈R) : w r=(h r:ℝ) := max_eq_left (hH₁.trans (hT₁.trans (hH' r hr)))
  have hW (r : ℕ) (hr : r∈R) : H ≤ w r := (hH' r hr).trans (le_max_left _ _)
  have hG (r : ℕ) (hr : r∈R) : a₁*w r+η*w r+2≤b*w r := by
    have h := (div_le_iff₀ (sub_pos.mpr hηb)).mp (hTX.trans (hW r hr))
    nlinarith only [h]
  have hT (r : ℕ) (hr : r∈R) : originBandParameter g r ≤ 1/2 := by
    simpa only [originBandParameter,one_div] using
      (inv_le_inv₀ (pow_pos hg₀ r) (by norm_num : (0:ℝ)<2)).mpr
        (hR₂ r ((le_max_left _ _).trans ((le_max_right _ _).trans (hR r hr))))
  have hJ (r : ℕ) (hr : r∈R) : ∃ j : ℕ,
      16*(w r+(r:ℝ)+1)≤a*g^j*w r ∧
      L*((2*(j:ℝ)+1)+(1-g⁻¹)⁻¹)≤c*min (r:ℝ) (w r) := by
    have hB : B ≤ (r:ℝ) := (Nat.le_ceil _).trans
      (Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_right _ _).trans (hR r hr))))
    refine hCharge r (w r) hB (le_max_right _ _) ?_
    rw [hw r hr]
    exact (add_le_add_left hT₂ _).trans (hH r hr)
  let J (r : ℕ) : ℕ := if hr : r∈R then Classical.choose (hJ r hr) else 0
  have hJ' (r : ℕ) (hr : r∈R) :
      16*(w r+(r:ℝ)+1)≤a*g^(J r)*w r ∧
      L*((2*(J r:ℝ)+1)+(1-g⁻¹)⁻¹)≤c*min (r:ℝ) (w r) := by
    simpa only [J,dif_pos hr] using Classical.choose_spec (hJ r hr)
  let t (r : ℕ) := originBandParameter g r
  let F (r : ℕ) := kacOriginJetSupport (t r) a b (w r)
  let q (r : ℕ) := ⌈a₁*w r⌉₊
  let d (r : ℕ) := ⌊η*w r⌋₊
  let ε (r : ℕ) := Real.exp (-(1/8:ℝ)*w r)
  let A : Set Ω := {ω | (∀ i≤n, |ξ i ω|≤(n:ℝ)+1) ∧ ∀ r∈R,
        (∀ i≤n, |ξ i ω|≤Real.exp (h r:ℝ)) ∧
        h r ≤ kacLogShortRootCount (fun i => ξ i ω) n (t r) ∧
        kacShortDerivativeGridGood (fun i => ξ i ω) n (h r) (t r)}
  change μ.real A ≤ _
  have hsum : (∑ r∈R,w r)=∑ r∈R,(h r:ℝ) := Finset.sum_congr rfl hw
  rw [←hsum]
  refine measureReal_originBand_joint_le_exp_height hξ hm R ha₀ ha₁₆ hg hL.le
    w hw₀ J (fun r hr => (hJ' r hr).1) (fun r hr => (hJ' r hr).2) F q d ε ?_ A ?_
  · intro r hr z
    exact hRate hξ hm hν r (w r) ((le_max_left _ _).trans (hR r hr)) (hT₁.trans (hW r hr)) _
      (kacOriginJetSupport_subset_coefficientBand hg₀ (hw₀ r) (hb.trans (by norm_num)) r) z
  · intro ω hω r hr j
    have hw' := hw r hr
    have ht : 0 < t r := originBandParameter_pos hg₀ r
    have hOrder (i : Fin (d r)) : 0 < q r+i.val ∧ 2*(q r+i.val)≤h r ∧
        kacOriginJetSupport (t r) ((q r+i.val:ℕ):ℝ) (((q r+i.val:ℕ):ℝ)+1) 1 ⊆ F r := by
      have h := kacOriginSelectedJet_orders ha ha₁ hb hη (hw₀ r) ht (hG r hr) i
      refine ⟨h.1,?_,h.2.2⟩
      have hf := h.2.1.trans_eq hw'
      exact_mod_cast hf
    have hh : 0 < h r := Nat.cast_pos.mp (by rw [←hw']; exact hw₀ r)
    have hHz : H₄ ≤ h r := Nat.cast_le.mp (hT₄.trans (hH' r hr))
    have hh₈ : 8≤w r := hH₃.trans (hT₃.trans (hW r hr))
    obtain ⟨hcap,hcount,hgrid⟩ := hω.2 r hr
    have hfull := hRoot (h r) n hHz hh (hN r hr).1
      (fun i => ξ i ω) ht (hT r hr) (F r) hOrder hω.1 hgrid hcount j
    have htail := hCut r (w r) (hT₃.trans (hW r hr)) (hT r hr) (F r) (Finset.range (n+1))
      (q r+j.val) (by
        have hh' : 2*((q r+j.val:ℕ):ℝ)≤(h r:ℝ) := by exact_mod_cast (hOrder j).2.1
        rw [hw']; linarith only [hh']) (hOrder j).2.2 (fun i => ξ i ω)
      (fun i hi => by rw [hw']; exact hcap i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    have hpre : Finset.range (originBandUpperIndex g r (w r)) ⊆ Finset.range (n+1) := by
      rw [hw']
      exact Finset.range_mono (hN r hr).2
    have hd := abs_normalizedLogJet_cutoff_le_of_tail hh₈ (F r) _ _ hpre (fun i => ξ i ω) j
      (by rw [hw']; exact hfull) htail
    simpa only [ε,show -(1/8:ℝ)*w r= -w r/8 by ring] using hd

end KacLimitSet2611

