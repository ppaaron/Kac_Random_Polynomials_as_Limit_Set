import KacLimitSet2611.RealForwardODE
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Squared distance along scalar trajectories. A restoring force
bounded below by a positive linear slope gives exponential decay. -/
open Filter Set
open scoped Topology

namespace KacLimitSet2611

theorem IsRealForwardSolution.hasDerivAt_of_pos {F u : ℝ → ℝ}
    (h : IsRealForwardSolution F u) {t : ℝ} (ht : 0<t) :
    HasDerivAt u (F (u t)) t :=
  (h t ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem realForwardSolution_sq_bound {F u : ℝ → ℝ} {a c : ℝ}
    (hu : IsRealForwardSolution F u)
    (hF : ∀ t ∈ Ici (0:ℝ), c*(u t-a)^2 ≤ -(u t-a)*F (u t)) :
    ∀ t ∈ Ici (0:ℝ), (u t-a)^2≤Real.exp (-(2*c*t))*(u 0-a)^2 := by
  let E (t : ℝ) := Real.exp (2*c*t)*(u t-a)^2
  have hE (t : ℝ) (ht : t∈Ici (0:ℝ)) :
      HasDerivWithinAt E
        (Real.exp (2*c*t)*(2*c*(u t-a)^2+2*(u t-a)*F (u t))) (Ici (0:ℝ)) t := by
    have hExp : HasDerivAt (fun t : ℝ => Real.exp (2*c*t))
        (Real.exp (2*c*t)*(2*c)) t := by
      simpa only [id_eq,mul_one] using (((hasDerivAt_id t).const_mul (2*c)).exp)
    convert hExp.hasDerivWithinAt.mul (((hu t ht).sub_const a).pow 2) using 1
    simp only [Nat.cast_ofNat,Nat.reduceSubDiff,pow_one,Pi.pow_apply]
    ring
  have hAnti : AntitoneOn E (Ici (0:ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun t ht => (hE t ht).continuousWithinAt)
      ?_ ?_
    · rw [interior_Ici]
      intro t ht
      exact ((hE t (mem_Ici.mpr (mem_Ioi.mp ht).le)).hasDerivAt (Ici_mem_nhds (mem_Ioi.mp ht))).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [((hE t (mem_Ici.mpr (mem_Ioi.mp ht).le)).hasDerivAt (Ici_mem_nhds (mem_Ioi.mp ht))).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      nlinarith only [hF t (mem_Ici.mpr (mem_Ioi.mp ht).le)]
  intro t ht
  have h := hAnti (self_mem_Ici : (0:ℝ)∈Ici 0) ht (mem_Ici.mp ht)
  change Real.exp (2*c*t)*(u t-a)^2≤Real.exp (2*c*0)*(u 0-a)^2 at h
  rw [mul_zero,Real.exp_zero,one_mul] at h
  rw [Real.exp_neg,←div_eq_inv_mul]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  simpa only [mul_comm ((u t-a)^2)] using h

theorem realForwardSolution_sq_monotone {F u : ℝ → ℝ} {a : ℝ}
    (hu : IsRealForwardSolution F u)
    (hF : ∀ t ∈ Ici (0:ℝ), 0≤(u t-a)*F (u t)) :
    MonotoneOn (fun t => (u t-a)^2) (Ici (0:ℝ)) := by
  have hD (t : ℝ) (ht : 0<t) :
      HasDerivAt (fun t => (u t-a)^2) (2*(u t-a)*F (u t)) t := by
    simpa only [Nat.cast_ofNat,Nat.reduceSubDiff,pow_one] using
      ((hu.hasDerivAt_of_pos ht).sub_const a).pow 2
  refine monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun t ht => (((hu t ht).sub_const a).pow 2).continuousWithinAt) ?_ ?_
  · rw [interior_Ici]
    exact fun t ht => (hD t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro t ht
    rw [(hD t ht).deriv]
    nlinarith only [hF t (mem_Ici.mpr (mem_Ioi.mp ht).le)]

theorem realForwardSolution_tendsto_of_restoring_slope {F u : ℝ → ℝ} {a c : ℝ}
    (hc : 0<c) (hu : IsRealForwardSolution F u)
    (hF : ∀ t ∈ Ici (0:ℝ), c*(u t-a)^2≤ -(u t-a)*F (u t)) :
    Tendsto u atTop (𝓝 a) := by
  have hT : Tendsto (fun t : ℝ => Real.exp (-(2*c*t))*(u 0-a)^2) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by positivity : 0<2*c))
    simpa only [Function.comp_apply,id_eq,zero_mul] using h.mul_const ((u 0-a)^2)
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [hT.eventually (eventually_lt_nhds (sq_pos_of_pos hδ)),
    eventually_ge_atTop (0:ℝ)] with t h₁ ht
  have h₂ := (realForwardSolution_sq_bound hu hF t ht).trans_lt h₁
  rw [Real.dist_eq]
  by_contra! hn
  have he := pow_le_pow_left₀ hδ.le hn 2
  rw [sq_abs] at he
  exact h₂.not_ge he

end KacLimitSet2611
