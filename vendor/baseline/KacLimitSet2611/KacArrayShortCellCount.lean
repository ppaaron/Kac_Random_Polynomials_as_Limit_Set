import KacLimitSet2611.GaussianArrayShortCellCount
import KacLimitSet2611.KacGaussianMainC1
import KacLimitSet2611.KacSignedSquareRootPrefix
import KacLimitSet2611.KacShortCellRootBound

/-! A large count in a short cell would force every Gaussian grid value
in that cell to be small. The summable grid bounds rule this out. -/
open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace KacLimitSet2611

theorem ae_perturbed_row_shortCell_zeroCounts_lt_threshold
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ g : ℕ → Ω → ℕ → ℝ) (hg : ∀ n, MeasurePreserving (g n) μ gaussianCoefficientMeasure)
    (M : ℕ → ℕ) (hM : ∀ᶠ n : ℕ in atTop, M n≤n+1)
    (a b : (n : ℕ) → Fin (M n) → ℝ) {L : ℝ} (hL : 0<L)
    (hgeom : ∀ᶠ n : ℕ in atTop, ∀ j, 0≤a n j ∧ L≤b n j-a n j ∧ b n j-a n j≤1/8)
    (hprefix : ∀ᵐ ω ∂μ, ∃ A≥0, ∀ᶠ n : ℕ in atTop, ∀ k≤n+1,
      |∑ i ∈ Finset.range k, ξ n ω i|≤A*Real.log ((n:ℝ)+1)*Real.sqrt ((k:ℝ)+1))
    (hclose : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ j : Fin (M n), ∀ t ∈ Icc (a n j) (b n j),
      |kacSechEval (ξ n ω) n t-gaussianRegularProcess t (g n ω)|≤(1/2:ℝ)^(gaussianMainCellRootThreshold n)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ j : Fin (M n),
      realRootCount (kacPolynomial (ξ n ω) n) (Icc (Real.tanh (a n j)) (Real.tanh (b n j))) <
        gaussianMainCellRootThreshold n := by
  have hl := ae_gaussian_row_shortCell_exists_large_sample g hg M hM a b hL
    (W:=1) (q:=1/2) (by norm_num) (by norm_num) (by norm_num)
    (hgeom.mono (fun _ hn j => ⟨(hn j).2.1,(hn j).2.2.trans (by norm_num)⟩))
  filter_upwards [hprefix,hclose,hl] with ω ⟨A,hA,hω⟩ hp ha
  have hlarge := ((Real.tendsto_sqrt_atTop).comp tendsto_log_degree_succ_atTop).eventually
    (eventually_ge_atTop (56*A+1))
  filter_upwards [hgeom,hω,hp,ha,hlarge,
    tendsto_log_degree_succ_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    tendsto_gaussianMainCellRootThreshold_atTop.eventually (eventually_ge_atTop (1:ℕ))]
    with n hn hpr hcl hsam hnL hs hh j
  let h := gaussianMainCellRootThreshold n
  let T := Real.log ((n:ℝ)+1)
  let m := gaussianCellSampleCount h
  let q : ℝ := 1/2
  obtain ⟨i,hi⟩ := hsam j
  let t := gaussianShortCellGrid (a n j) (b n j-a n j) m i
  have ht : t∈Icc (a n j) (b n j) := by
    simpa only [t,add_sub_cancel] using gaussianShortCellGrid_mem
      (a:=a n j) ((hL.trans_le (hn j).2.1).le) m i
  have hab : a n j≤b n j := by linarith only [hL,(hn j).2.1]
  by_contra! hcount
  have hP : kacPolynomial (ξ n ω) n≠0 := by
    intro hP
    rw [hP,realRootCount_zero] at hcount
    omega
  have hsmall := abs_kacSechEval_le_of_many_short_cell_roots (hn j).1 hab (hn j).2.2
    (mul_nonneg hA (zero_le_one.trans hs)) hP hpr hcount ht
  have hclose := hcl j t ht
  have hH : T^(3/4:ℝ)≤(h:ℝ) := Nat.le_ceil _
  have hbound : 56*(A*T)+1 ≤ (h:ℝ)^2 := by
    have hpow : T*Real.sqrt T≤(h:ℝ)^2 := by
      have hp := pow_le_pow_left₀ (Real.rpow_nonneg (zero_le_one.trans hs) _) hH 2
      rw [←Real.rpow_natCast,←Real.rpow_mul (zero_le_one.trans hs)] at hp
      have hT : T*Real.sqrt T=T^((3/4:ℝ)*2) := by
        rw [Real.sqrt_eq_rpow]
        conv_lhs => lhs; rw [←Real.rpow_one T]
        rw [←Real.rpow_add (zero_lt_one.trans_le hs)]
        congr 1
        norm_num
      simpa only [hT,Nat.cast_ofNat] using hp
    exact (by
      have hh' := mul_le_mul_of_nonneg_right (show 56*A+1≤Real.sqrt T from hnL)
        (zero_le_one.trans hs)
      nlinarith only [hh',hs] : 56*(A*T)+1 ≤ T*Real.sqrt T).trans hpow
  have hG : |gaussianRegularProcess t (g n ω)|≤(h:ℝ)^2*q^h := by
    have htri : |gaussianRegularProcess t (g n ω)| ≤
        |kacSechEval (ξ n ω) n t|+
          |kacSechEval (ξ n ω) n t-gaussianRegularProcess t (g n ω)| := by
      let F := kacSechEval (ξ n ω) n t
      let G := gaussianRegularProcess t (g n ω)
      calc
        |G| = |(G-F)+F| := by rw [sub_add_cancel]
        _ ≤ |G-F|+|F| := abs_add_le _ _
        _ = |F|+|F-G| := by rw [abs_sub_comm G F,add_comm]
    refine htri.trans ((add_le_add hsmall hclose).trans ?_)
    change (56*(A*T))*q^h+q^h≤_
    rw [←add_one_mul]
    exact mul_le_mul_of_nonneg_right hbound (pow_nonneg (by unfold q; norm_num) _)
  exact (not_lt_of_ge hG) (by simpa only [t,m,h,q,one_mul] using hi)

end KacLimitSet2611

