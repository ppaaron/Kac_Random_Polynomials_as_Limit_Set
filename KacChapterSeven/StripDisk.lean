import KacChapterSeven.TaperPartial

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 Metric

theorem interval_value_of_nonzero {ξ : ℕ → ℝ} {n k : ℕ} {a r R H : ℝ}
    (hξ : kacPolynomial ξ n ≠ 0) (hr : 0 ≤ r) (hrR : r < R)
    (hM : ∀ z ∈ sphere (0:ℂ) R, ‖kacComplexEval ξ n ((a:ℂ)+z)‖ ≤ H)
    (hroots : k ≤ {x | x ∈ Icc a (a+r) ∧ kacEval ξ n x=0}.ncard) {y : ℝ} (hy : y ∈ Icc a (a+r)) :
    |kacEval ξ n y| ≤ H*(r/R)^k := by
  let f (z : ℂ) := kacComplexEval ξ n ((a:ℂ)+z)
  let S := {x | x ∈ Icc a (a+r) ∧ kacEval ξ n x=0}
  have hS : S.Finite := (Polynomial.finite_setOf_isRoot hξ).subset
    (fun x hx => by change (kacPolynomial ξ n).eval x=0; rw [kacPolynomial_eval]; exact hx.2)
  have hk : k ≤ hS.toFinset.card := by rw [←Set.ncard_eq_toFinset_card S hS]; exact hroots
  obtain ⟨roots,hsub,hlen⟩ := Finset.exists_subset_card_eq hk
  let sites := (roots.sort (· ≤ ·)).map (fun x => x-a)
  have hnodup : sites.Nodup := (roots.sort_nodup _).map (fun _ _ h => by linarith)
  have hsites : ∀ x ∈ sites, x ∈ Icc 0 r ∧ f (x:ℂ)=0 := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    have hz : u ∈ S := hS.mem_toFinset.mp (hsub ((Finset.mem_sort _).mp hu))
    refine ⟨⟨sub_nonneg.mpr hz.1.1,by linarith [hz.1.2]⟩,?_⟩
    have hsum : (a:ℂ)+((u-a:ℝ):ℂ)=(u:ℂ) := by push_cast; ring
    simp only [f,hsum,kacComplexEval_ofReal,hz.2,Complex.ofReal_zero]
  have ha : AnalyticOnNhd ℂ f (closedBall 0 R) := by
    intro z _
    unfold f kacComplexEval
    exact Finset.analyticAt_fun_sum _ (fun j _ => analyticAt_const.mul
      ((analyticAt_const.add analyticAt_id).pow j))
  have hw : y-a ∈ Icc 0 r := ⟨sub_nonneg.mpr hy.1,by linarith [hy.2]⟩
  have h := analytic_disk_real_zero_list_bound hr hrR ha hM hnodup hsites hw
  have hlen' : sites.length=k := by simp [sites,hlen]
  have hsum : (a:ℂ)+((y-a:ℝ):ℂ)=(y:ℂ) := by push_cast; ring
  simpa only [f,hsum,kacComplexEval_ofReal,Complex.norm_real,Real.norm_eq_abs,hlen'] using h

theorem strip_root_bound {n : ℕ} {u : Path} {A a r : ℝ}
    (ha : 1 < A) (hr : 0 < r)
    (hM : ∀ z ∈ sphere (0:ℂ) (2*r), ‖kacComplexEval u n ((a:ℂ)+z)‖ ≤ Real.sqrt n * A^4)
    (hv : Real.sqrt n/A^3 < |kacEval u n a|) :
    realRootCount (kacPolynomial u n) (Icc a (a+r)) ≤ sampleCount A := by
  have hp := zero_lt_one.trans ha
  have hu : kacPolynomial u n ≠ 0 := by
    intro h
    rw [← kacPolynomial_eval,h,Polynomial.eval_zero,abs_zero] at hv
    exact (not_lt_of_ge (by positivity)) hv
  by_contra! hc
  rw [realRootCount_eq_ncard_kacEval_of_ne_zero hu] at hc
  have ht := interval_value_of_nonzero hu hr.le (show r < 2*r by linarith)
    hM hc.le (show a ∈ Icc a (a+r) from ⟨le_rfl,by linarith⟩)
  rw [show r/(2*r)=1/2 by field_simp] at ht
  have hl := (pow_le_pow_left₀ (by norm_num) (by norm_num : (1:ℝ)/2 ≤ 3/4) _).trans (cover_budget ha)
  have hu' := ht.trans (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ Real.sqrt n * A^4))
  apply (not_lt_of_ge (hu'.trans ?_)) hv
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha.le (by decide)) (by positivity)

end KacChapterSeven
