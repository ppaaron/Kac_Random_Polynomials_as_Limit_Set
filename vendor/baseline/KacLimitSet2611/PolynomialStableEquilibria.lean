import KacLimitSet2611.PolynomialODEBasics
import KacLimitSet2611.PolynomialPotentialExtrema

/-! The sign of a simple derivative classifies asymptotic stability.
The stable solution is constructed using a bounded Lipschitz extension
and stays in the region where it solves the original polynomial ODE. -/
open Filter Metric Polynomial Set
open scoped Topology NNReal

namespace KacLimitSet2611

def IsPolynomialAsymptoticallyStableEquilibrium (p : ℝ[X]) (a : ℝ) : Prop :=
  p.IsRoot a ∧ ∀ ε>0, ∃ δ>0, ∀ x : ℝ, |x-a|<δ →
    ∃ u : ℝ → ℝ, u 0=x ∧ IsRealForwardSolution (fun y => -p.eval y) u ∧
      (∀ t∈Ici (0:ℝ), |u t-a|<ε) ∧ Tendsto u atTop (𝓝 a)

theorem polynomial_asymptotically_stable_of_derivative_pos
    {p : ℝ[X]} {a : ℝ} (ha : p.IsRoot a) (hd : 0<p.derivative.eval a) :
    IsPolynomialAsymptoticallyStableEquilibrium p a := by
  obtain ⟨r,hr,c,hc,hSlope⟩ := exists_polynomial_restoring_slope ha hd
  let C (x : ℝ) := max (a-r) (min (a+r) x)
  let J := Icc (a-r) (a+r)
  have hC (x : ℝ) : C x∈J :=
    ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hId {x : ℝ} (hx : x∈J) : C x=x := by
    unfold C
    rw [min_eq_right hx.2,max_eq_right hx.1]
  let F (x : ℝ) := -p.eval (C x)
  have hCL : LipschitzWith 1 C :=
    (LipschitzWith.id.const_min (a+r)).const_max (a-r)
  obtain ⟨K,hK⟩ := exists_polynomial_eval_lipschitzOnWith_Icc p (a-r) (a+r)
  have hL : LipschitzWith K F := by
    rw [←lipschitzOnWith_univ]
    simpa only [mul_one] using hK.neg.comp hCL.lipschitzOnWith (fun x _ => hC x)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=a-r) (b:=a+r)).exists_bound_of_continuousOn
    p.continuous.continuousOn
  let B₀ : ℝ≥0 := ⟨max B 0,le_max_right _ _⟩
  have hCap (x : ℝ) : ‖F x‖≤(B₀:ℝ) := by
    unfold F
    rw [norm_neg]
    exact (hB (C x) (hC x)).trans (le_max_left _ _)
  have hF (x : ℝ) : (x-a)*F x≤0 := by
    by_cases hx : x=a
    · simp [hx]
    rcases lt_or_gt_of_ne hx with hx | hx
    · have hy : C x<a := max_lt (by linarith) ((min_le_right _ _).trans_lt hx)
      have hP := (mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr hy.ne))).trans_le
        (hSlope (C x) (hC x))
      have hp : p.eval (C x)<0 := by
        rcases mul_pos_iff.mp hP with h | h
        · exact False.elim ((sub_neg.mpr hy).not_gt h.1)
        · exact h.2
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.le) (neg_nonneg.mpr hp.le)
    · have hy : a<C x := (lt_min (by linarith) hx).trans_le (le_max_right _ _)
      have hP := (mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr hy.ne'))).trans_le
        (hSlope (C x) (hC x))
      have hp : 0<p.eval (C x) := by
        rcases mul_pos_iff.mp hP with h | h
        · exact h.2
        · exact False.elim ((not_lt_of_ge (sub_nonneg.mpr hy.le)) h.1)
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.le) (neg_nonpos.mpr hp.le)
  refine ⟨ha,fun ε hε => ⟨min ε r,lt_min hε hr,fun x hx => ?_⟩⟩
  obtain ⟨u,hu₀,hu⟩ := exists_real_forward_solution_of_bounded_lipschitz hL hCap x
  have hSq (t : ℝ) (ht : t∈Ici (0:ℝ)) : |u t-a|≤|x-a| := by
    have h := realForwardSolution_sq_bound (c:=0) hu
      (fun z _ => by simpa only [zero_mul,neg_mul,neg_nonneg] using hF (u z)) t ht
    exact sq_le_sq.mp (by simpa [hu₀] using h)
  have hStay (t : ℝ) (ht : t∈Ici (0:ℝ)) : u t∈J := by
    have h := ((hSq t ht).trans_lt hx).le.trans (min_le_right _ _)
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
  have hU : IsRealForwardSolution (fun x => -p.eval x) u := by
    intro t ht
    have h := hu t ht
    change HasDerivWithinAt u (-p.eval (C (u t))) (Ici (0:ℝ)) t at h
    rwa [hId (hStay t ht)] at h
  refine ⟨u,hu₀,hU,fun t ht => ((hSq t ht).trans_lt hx).trans_le (min_le_left _ _),?_⟩
  apply realForwardSolution_tendsto_of_restoring_slope hc hU
  intro t ht
  have h := hSlope (u t) (hStay t ht)
  linarith only [h]

theorem polynomial_not_asymptotically_stable_of_derivative_neg
    {p : ℝ[X]} {a : ℝ} (ha : p.IsRoot a) (hd : p.derivative.eval a<0) :
    ¬IsPolynomialAsymptoticallyStableEquilibrium p a := by
  have ha' : (-p).IsRoot a := by
    change (-p).eval a=0
    rw [eval_neg,show p.eval a=0 from ha,neg_zero]
  have hd' : 0<(-p).derivative.eval a := by
    rw [derivative_neg,eval_neg]
    exact neg_pos.mpr hd
  obtain ⟨r,hr,c,hc,hSlope⟩ := exists_polynomial_restoring_slope ha' hd'
  intro h
  obtain ⟨δ,hδ,hAny⟩ := h.2 r hr
  let x := a+δ/2
  have hx : |x-a|<δ := by
    rw [show x-a=δ/2 by unfold x; ring,abs_of_pos (half_pos hδ)]
    linarith
  obtain ⟨u,h₀,hu,hStay,hT⟩ := hAny x hx
  have hM := realForwardSolution_sq_monotone (a:=a) hu (by
    intro t ht
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hStay t ht).le
    have hMem : u t∈Icc (a-r) (a+r) := ⟨by linarith only [h₁],by linarith only [h₂]⟩
    have hp := (mul_nonneg hc.le (sq_nonneg (u t-a))).trans (hSlope (u t) hMem)
    simpa only [eval_neg] using hp)
  have h₁ : ∀ᶠ t : ℝ in atTop, (x-a)^2≤(u t-a)^2 := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [←h₀]
    exact hM self_mem_Ici (mem_Ici.mpr ht) ht
  have h₂ : Tendsto (fun t => (u t-a)^2) atTop (𝓝 0) := by
    have h := (hT.sub (tendsto_const_nhds (x:=a))).pow 2
    simpa only [sub_self,zero_pow (by decide : (2:ℕ)≠0)] using h
  have hContra := ge_of_tendsto h₂ h₁
  have hPos : 0<(x-a)^2 := sq_pos_of_pos (by unfold x; linarith)
  exact hPos.not_ge hContra

theorem isPolynomialAsymptoticallyStableEquilibrium_iff_nondegenerate_minimum
    {p : ℝ[X]} (hp : p.Separable) (a : ℝ) :
    IsPolynomialAsymptoticallyStableEquilibrium p a ↔
      a∈polynomialPotentialNondegenerateExtrema p true := by
  rw [polynomialPotentialNondegenerateExtrema_eq_roots_filter hp true,Finset.mem_coe,
    Finset.mem_filter,Multiset.mem_toFinset,mem_roots hp.ne_zero,decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    rcases lt_or_gt_of_ne (separablePolynomial_derivative_eval_ne_zero hp h.1) with hD | hD
    · exact False.elim (polynomial_not_asymptotically_stable_of_derivative_neg h.1 hD h)
    · exact hD
  · rintro ⟨hR,hD⟩
    exact polynomial_asymptotically_stable_of_derivative_pos hR hD

end KacLimitSet2611
