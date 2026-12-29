import KacLimitSet2611.KacOriginJetRate
import KacLimitSet2611.KacOriginShortRootToJet

/-! The single short-interval count has any prescribed exponential
tail rate on the coefficient and derivative grid good events. -/
open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped Topology

namespace KacLimitSet2611

theorem kacOriginSelectedJet_orders {a a₁ b η h t : ℝ}
    (ha : a≤a₁) (ha₁ : 0 < a₁) (hb : b≤1/2) (hη : 0 < η) (hh : 0 < h)
    (ht : 0 < t) (hgeom : a₁*h+η*h+2≤b*h)
    (j : Fin ⌊η*h⌋₊) :
    let q := ⌈a₁*h⌉₊+j.val
    0 < q ∧ 2*(q:ℝ)≤h ∧
      kacOriginJetSupport t (q:ℝ) ((q:ℝ)+1) 1 ⊆ kacOriginJetSupport t a b h := by
  let q := ⌈a₁*h⌉₊+j.val
  have hQ₁ : a₁*h≤(q:ℝ) := by
    unfold q
    rw [Nat.cast_add]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hQ₀ : (0:ℝ)<(q:ℝ) := (mul_pos ha₁ hh).trans_le hQ₁
  have hJ : (j.val:ℝ)≤η*h := (Nat.cast_le.mpr j.isLt.le).trans
    (Nat.floor_le (mul_nonneg hη.le hh.le))
  have hQ₂ : (q:ℝ)+1≤b*h := by
    have h := Nat.ceil_lt_add_one (mul_nonneg ha₁.le hh.le)
    unfold q
    rw [Nat.cast_add]
    linarith only [h,hJ,hgeom]
  refine ⟨Nat.cast_pos.mp hQ₀,?_,?_⟩
  · have hB := mul_le_mul_of_nonneg_right hb hh.le
    linarith only [hQ₂,hB]
  · intro i hi
    have H := (mem_kacOriginJetSupport ht i).mp hi
    simp only [mul_one] at H
    exact (mem_kacOriginJetSupport ht i).mpr
      ⟨((mul_le_mul_of_nonneg_right ha hh.le).trans hQ₁).trans H.1,H.2.trans_le hQ₂⟩

noncomputable def kacShortDerivativeGridGood (ξ : ℕ → ℝ) (n h : ℕ) (t : ℝ) : Prop :=
  ∀ i : Fin ((n+1)^4+1),
    |iteratedDeriv h (kacLogCoordinateEval ξ n) (intervalSampleGrid t (t+t/64) i)| ≤
      kacLogDerivativeEnvelope t h*Real.exp ((h:ℝ)/4)

set_option maxHeartbeats 700000 in
theorem exists_shortRootCount_good_exponential_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ μ) (hm : ∀ i,Measurable (ξ i))
    {a a₁ b r p L : ℝ} (ha : a≤a₁) (ha₁ : 0 < a₁) (hab : a₁ < b) (hb : b≤1/2)
    (hr : 0 < r) (hp : 0 < p) (hp₁ : p≤1) (hL : 0 < L)
    (hν : ∀ i z, (μ.map (ξ i)).real (Icc (z-r) (z+r))≤1-p) :
    ∃ T > 0, ∃ H : ℕ, ∀ (n h : ℕ), H≤h → h≤n → ∀ t : ℝ, 0 < t → t≤T →
      kacOriginJetSupport t a b (h:ℝ) ⊆ Finset.range (n+1) →
      μ.real {ω | h≤kacLogShortRootCount (fun i => ξ i ω) n t ∧
          (∀ i≤n,|ξ i ω|≤(n:ℝ)+1) ∧ kacShortDerivativeGridGood (fun i => ξ i ω) n h t}
        ≤ Real.exp (-(L*(h:ℝ))) := by
  obtain ⟨η,hη,hηb,hBase,hExp⟩ :=
    exists_kacOriginLogJet_dimension_fraction ha₁ hab (show (0:ℝ)<1/4 by norm_num)
  obtain ⟨T,hT,H₁,hH₁,hRate⟩ := exists_kacOriginLogJet_box_exponential_rate hξ hm ha₁ ha
    (show (0:ℝ)<1/4 by norm_num) hη hηb hBase hExp hr hp hp₁ hν hL
  obtain ⟨H₂,hRoot⟩ := exists_shortRootCount_subset_small_jet
  let R := max H₁ (3/(b-a₁-η))
  let H := max H₂ ⌈R⌉₊
  have hT' : 0 < min T (1/2) := lt_min hT (by norm_num)
  refine ⟨min T (1/2),hT',H,?_⟩
  intro n h hh hn t ht htT hD
  have hH : R≤(h:ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr ((le_max_right H₂ ⌈R⌉₊).trans hh))
  have hH₁' : H₁≤(h:ℝ) := (le_max_left _ _).trans hH
  have h₁ : (1:ℝ)≤h := hH₁.trans hH₁'
  have h₀ : (0:ℝ)<(h:ℝ) := zero_lt_one.trans_le h₁
  have hΓ : 0 < b-a₁-η := sub_pos.mpr hηb
  have hGeom : a₁*(h:ℝ)+η*(h:ℝ)+2≤b*(h:ℝ) := by
    have h := (div_le_iff₀ hΓ).mp ((le_max_right H₁ _).trans hH)
    nlinarith only [h]
  let F := kacOriginJetSupport t a b (h:ℝ)
  let q := ⌈a₁*(h:ℝ)⌉₊
  let d := ⌊η*(h:ℝ)⌋₊
  have hO (j : Fin d) : 0 < q+j.val ∧ 2*(q+j.val)≤h ∧
      kacOriginJetSupport t ((q+j.val:ℕ):ℝ) (((q+j.val:ℕ):ℝ)+1) 1 ⊆ F := by
    have h := kacOriginSelectedJet_orders ha ha₁ hb hη h₀ ht hGeom j
    refine ⟨h.1,?_,h.2.2⟩
    exact_mod_cast h.2.1
  have hTail := hRate t (h:ℝ) ht (htT.trans (min_le_left _ _)) hH₁'
    (Finset.range (n+1)) hD (0 : Fin d → ℝ)
  refine (measureReal_mono ?_).trans hTail
  intro ω hω
  have hsub := hRoot h n ((le_max_left _ _).trans hh) (Nat.cast_pos.mp h₀) hn
    (fun i => ξ i ω) ht (htT.trans (min_le_right _ _)) F hO hω.2.1 hω.2.2 hω.1
  intro j
  simpa only [Pi.zero_apply,sub_zero,show -(1/4:ℝ)*(h:ℝ)= -(h:ℝ)/4 by ring] using hsub j

end KacLimitSet2611

