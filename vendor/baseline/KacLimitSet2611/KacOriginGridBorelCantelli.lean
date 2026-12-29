import KacLimitSet2611.KacOriginTailSummability
import KacLimitSet2611.KacOriginShortRootProbability
import KacLimitSet2611.KacOriginGeometricBands

/-! The grid estimates hold simultaneously for the bands and heights
of every sufficiently large degree. The different rows may overlap. -/
open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped Topology BigOperators

namespace KacLimitSet2611

set_option maxHeartbeats 900000 in
theorem ae_eventually_origin_derivative_grids_good
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ : ℕ → ℕ → Ω → ℝ) (hi : ∀ n,iIndepFun (ξ n) μ)
    (hm : ∀ n i,Measurable (ξ n i))
    {A a g : ℝ} (hA : 0≤A) (ha : 0 < a) (hg : 1≤g)
    (hf : ∀ n i τ, |τ|≤a → Integrable (fun ω => Real.exp (τ*ξ n i ω)) μ ∧
      mgf (ξ n i) μ τ≤Real.exp (A*τ^2))
    (S : ℕ → Finset ℕ) (h₀ T : ℕ → ℕ)
    (hS : ∀ᶠ n : ℕ in atTop, S n⊆Finset.range (n+1))
    (hT : ∀ᶠ n : ℕ in atTop, T n≤n)
    (hh₀ : ∀ᶠ n : ℕ in atTop, 0 < h₀ n)
    (hlog : ∀ᶠ n : ℕ in atTop, 8*Real.log (Real.log ((n:ℝ)+3))≤(h₀ n:ℝ)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ r∈ S n, ∀ h∈Finset.Icc (h₀ n) (T n),
      kacShortDerivativeGridGood (fun i => ξ n i ω) n h (originBandParameter g r) := by
  let C := 2*Real.exp (A*a^2)
  let E (n : ℕ) (r : S n) (h : Finset.Icc (h₀ n) (T n)) :=
    {ω | ¬kacShortDerivativeGridGood (fun i => ξ n i ω) n h (originBandParameter g r)}
  let U (n : ℕ) := ⋃ r : S n,⋃ h : Finset.Icc (h₀ n) (T n), E n r h
  have hC : 0<C := by unfold C; positivity
  have hs := summable_poly_exp_exp_of_loglog_height ha hC.le 7 hlog
  have hSu : Summable (fun n => μ.real (U n)) := by
    apply hs.of_norm_bounded_eventually_nat
    filter_upwards [hS,hT,hh₀] with n hSn hTn hhn
    let N := (n:ℝ)+1
    let M := (n:ℝ)+3
    let B := (N^4+1)*C*Real.exp (-(a*Real.exp ((h₀ n:ℝ)/4)))
    have hB : 0≤B := by unfold B; positivity
    have hN : 0 < N := by unfold N; positivity
    have hM : 0 < M := by unfold M; positivity
    have hNM : N ≤ M := by dsimp [N,M]; linarith
    have hM₂ : 2≤M := by have h := Nat.cast_nonneg (α:=ℝ) n; dsimp [M]; linarith
    have hM' : 1≤M := (by norm_num : (1:ℝ)≤2).trans hM₂
    have hN' : N^4+1≤M^5 := by
      have h := pow_le_pow_left₀ hN.le hNM 4
      have hM₄ : 1≤M^4 := one_le_pow₀ hM'
      calc
        _ ≤ M^4+1 := add_le_add_left h 1
        _ ≤ 2*M^4 := by linarith only [hM₄]
        _ ≤ _ := by
          rw [show M^5=M^4*M from pow_succ M 4]
          simpa only [mul_comm (M^4)] using mul_le_mul_of_nonneg_right hM₂ (by positivity : 0≤M^4)
    have hE (r : S n) (h : Finset.Icc (h₀ n) (T n)) : μ.real (E n r h)≤B := by
      have ht := originBandParameter_pos (zero_lt_one.trans_le hg) r.val
      have ht₁ : originBandParameter g r.val≤1 := by
        have h := originBandParameter_antitone hg (Nat.zero_le r.val)
        simpa only [originBandParameter,pow_zero,inv_one] using h
      have hh := Finset.mem_Icc.mp h.property
      have hh₁ : 0 < h.val := hhn.trans_le hh.1
      have hF := measureReal_kacLogDerivative_short_grid_failure_le (hi n) (hm n) hA ha (hf n)
        ht ht₁ n hh₁
      have he : E n r h={ω | ∃ j : Fin ((n+1)^4+1),
        kacLogDerivativeEnvelope (originBandParameter g r) h*Real.exp ((h.val:ℝ)/4) <
          |iteratedDeriv h (kacLogCoordinateEval (fun i => ξ n i ω) n)
            (intervalSampleGrid (originBandParameter g r)
              (originBandParameter g r+originBandParameter g r/64) j)|} := by
        ext ω
        simp only [E,Set.mem_setOf_eq,kacShortDerivativeGridGood,not_forall,not_le]
      rw [he]
      refine hF.trans ?_
      apply mul_le_mul_of_nonneg_left _ (show 0≤(N^4+1)*C by positivity)
      apply Real.exp_le_exp.mpr
      have hh' : (h₀ n:ℝ)≤(h.val:ℝ) := Nat.cast_le.mpr hh.1
      exact neg_le_neg (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right hh' (by norm_num))) ha.le)
    have hHsub : (Finset.Icc (h₀ n) (T n)) ⊆ Finset.range (n+1) := by
      intro h hh
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Icc.mp hh).2.trans hTn))
    have hCardS : ((S n).card:ℝ)≤N := by
      have h := Finset.card_le_card hSn
      rw [Finset.card_range] at h
      simpa only [N,Nat.cast_add,Nat.cast_one] using (Nat.cast_le (α:=ℝ)).mpr h
    have hCardH : ((Finset.Icc (h₀ n) (T n)).card:ℝ)≤N := by
      have h := Finset.card_le_card hHsub
      rw [Finset.card_range] at h
      simpa only [N,Nat.cast_add,Nat.cast_one] using (Nat.cast_le (α:=ℝ)).mpr h
    rw [Real.norm_of_nonneg measureReal_nonneg]
    calc
      _ ≤ ∑ r : S n,∑ h : Finset.Icc (h₀ n) (T n),μ.real (E n r h) := by
        unfold U
        exact (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum
          (fun r _ => measureReal_iUnion_fintype_le _))
      _ ≤ ∑ _r : S n,∑ _h : Finset.Icc (h₀ n) (T n),B :=
        Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun h _ => hE r h))
      _ = ((S n).card:ℝ)*(((Finset.Icc (h₀ n) (T n)).card:ℝ)*B) := by simp
      _ ≤ N*(N*B) := mul_le_mul hCardS (mul_le_mul_of_nonneg_right hCardH hB)
        (by positivity) hN.le
      _ ≤ C*M^7*Real.exp (-a*Real.exp ((h₀ n:ℝ)/4)) := by
        unfold B
        have H := mul_le_mul (pow_le_pow_left₀ hN.le hNM 2) hN' (by positivity) (by positivity)
        calc
          _ = (N^2*(N^4+1))*(C*Real.exp (-(a*Real.exp ((h₀ n:ℝ)/4)))) := by ring
          _ ≤ (M^2*M^5)*(C*Real.exp (-(a*Real.exp ((h₀ n:ℝ)/4)))) :=
            mul_le_mul_of_nonneg_right H (by positivity)
          _ = _ := by rw [←pow_add,show (2:ℕ)+5=7 by decide]; ring
  filter_upwards [ae_eventually_notMem_of_summable_measureReal hSu] with ω hω
  filter_upwards [hω] with n hn
  intro r hr h hh
  by_contra! hf
  exact hn (Set.mem_iUnion.mpr ⟨⟨r,hr⟩,Set.mem_iUnion.mpr ⟨⟨h,hh⟩,hf⟩⟩)

end KacLimitSet2611

