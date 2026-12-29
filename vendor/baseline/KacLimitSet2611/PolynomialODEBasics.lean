import KacLimitSet2611.RealForwardEnergy
import KacLimitSet2611.PolynomialAdjacentRootSigns

/-! A polynomial vector field is Lipschitz on each compact interval.
Near a positive simple derivative, its restoring slope is uniform. -/
open Filter Metric Polynomial Set
open scoped Topology NNReal

namespace KacLimitSet2611

theorem exists_polynomial_eval_lipschitzOnWith_Icc (p : ℝ[X]) (a b : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun x => p.eval x) (Icc a b) := by
  obtain ⟨K,hK⟩ := (isCompact_Icc (a:=a) (b:=b)).exists_bound_of_continuousOn
    p.derivative.continuous.continuousOn
  refine ⟨⟨max K 0,le_max_right _ _⟩,?_⟩
  apply (convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun x _ => (p.hasDerivAt x).hasDerivWithinAt)
  exact fun x hx => (hK x hx).trans (le_max_left _ _)

theorem polynomial_forward_solutions_eqOn_of_eq_initial
    (p : ℝ[X]) {u v : ℝ → ℝ}
    (hu : IsRealForwardSolution (fun x => -p.eval x) u)
    (hv : IsRealForwardSolution (fun x => -p.eval x) v) (h₀ : u 0=v 0) :
    EqOn u v (Ici (0:ℝ)) := by
  intro t ht
  let S := Icc (0:ℝ) t
  have hSU : S⊆Ici (0:ℝ) := fun _ h => h.1
  have hUc : ContinuousOn u S := fun z hz => (hu z (hSU hz)).continuousWithinAt.mono hSU
  have hVc : ContinuousOn v S := fun z hz => (hv z (hSU hz)).continuousWithinAt.mono hSU
  obtain ⟨A,hA⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=t)).exists_bound_of_continuousOn hUc
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=t)).exists_bound_of_continuousOn hVc
  let R := max A B
  obtain ⟨K,hK⟩ := exists_polynomial_eval_lipschitzOnWith_Icc p (-R) R
  have hEq : EqOn u v S := by
    apply ODE_solution_unique_of_mem_Icc_right
      (v:=fun _ x => -p.eval x) (s:=fun _ => Icc (-R) R)
      (fun _ _ => hK.neg) hUc _ _ hVc _ _ h₀
    · intro z hz
      exact (hu z hz.1).mono (Ici_subset_Ici.mpr hz.1)
    · intro z hz
      apply abs_le.mp
      exact ((Real.norm_eq_abs (u z)) ▸ hA z ⟨hz.1,hz.2.le⟩).trans (le_max_left _ _)
    · intro z hz
      exact (hv z hz.1).mono (Ici_subset_Ici.mpr hz.1)
    · intro z hz
      apply abs_le.mp
      exact ((Real.norm_eq_abs (v z)) ▸ hB z ⟨hz.1,hz.2.le⟩).trans (le_max_right _ _)
  exact hEq ⟨ht,le_rfl⟩

theorem exists_polynomial_restoring_slope {p : ℝ[X]} {a : ℝ} (ha : p.IsRoot a)
    (hd : 0<p.derivative.eval a) :
    ∃ r>0, ∃ c>0, ∀ x∈Icc (a-r) (a+r), c*(x-a)^2 ≤ (x-a)*p.eval x := by
  let c := p.derivative.eval a/2
  have hc : 0<c := half_pos hd
  have hE : ∀ᶠ x in 𝓝 a,c<p.derivative.eval x :=
    p.derivative.continuous.continuousAt.eventually (eventually_gt_nhds (by unfold c; linarith))
  obtain ⟨d,hd₀,hdB⟩ := Metric.mem_nhds_iff.mp hE
  let r := d/2
  have hr : 0<r := half_pos hd₀
  let S := Icc (a-r) (a+r)
  have hDa (x : ℝ) (hx : x∈S) : c<p.derivative.eval x := by
    apply hdB
    rw [mem_ball,Real.dist_eq]
    have hX : |x-a|≤r := (abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩)
    exact hX.trans_lt (by unfold r; linarith)
  let D (x : ℝ) := p.eval x-c*(x-a)
  have hD (x : ℝ) : HasDerivAt D (p.derivative.eval x-c) x := by
    have h := (p.hasDerivAt x).sub (((hasDerivAt_id x).sub_const a).const_mul c)
    simpa only [id_eq,mul_one] using h
  have hM : MonotoneOn D S := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (hD x).continuousAt.continuousWithinAt)
      (fun x _ => (hD x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hD x).deriv]
    exact sub_nonneg.mpr (hDa x (interior_subset hx)).le
  have hA : a∈S := ⟨by linarith,by linarith⟩
  have he : D a=0 := by
    unfold D
    rw [show p.eval a=0 from ha,sub_self,mul_zero,sub_zero]
  refine ⟨r,hr,c,hc,fun x hx => ?_⟩
  have hP : 0≤(x-a)*D x := by
    rcases le_total a x with hax | hxa
    · apply mul_nonneg (sub_nonneg.mpr hax)
      simpa only [he] using hM hA hx hax
    · apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxa)
      simpa only [he] using hM hx hA hxa
  unfold D at hP
  nlinarith only [hP]

end KacLimitSet2611
