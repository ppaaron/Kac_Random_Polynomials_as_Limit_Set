import KacChapterSeven.RunnerAggregate

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem mass_nn {w x : Path} (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 < x i) (D : ℕ) (s : Finset ℕ)
    (j : ℕ) : 0 ≤ runnerMass D s w j x :=
  Finset.sum_nonneg (fun _ _ => runner_nonneg hw hx _ _ _)

theorem error_volume {D : ℕ} (hD : 0 < D) {w : Path} (hw : ∀ i, 0 < w i)
    (s : Finset ℕ) (j : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    (1-L)*clocks.real (raceError D s w L j) ≤ ((∑ i ∈ s, w i)/D) *
      (L * (∫ x in raceWin s w j, raceTime w j x ∂clocks) +
       ((∑ i ∈ s, w i)/D) * ∫ x in raceWin s w j, raceTime w j x ^ 2 ∂clocks) := by
  let E := raceError D s w L j
  let W := raceWin s w j
  have ht : IntegrableOn (raceTime w j) W clocks := by
    simpa only [pow_one] using (time_integrable w j 1).integrableOn (s:=W)
  have hm : IntegrableOn (fun x => raceTime w j x * runnerMass D s w j x) W clocks := by
    simpa only [pow_one] using mass_integrable hw s D j 1
  have hl : IntegrableOn (fun x => raceTime w j x ^ (0+1) * (L+runnerMass D s w j x)) W clocks := by
    simp only [Nat.zero_add,pow_one,mul_add]
    exact (ht.mul_const _).add hm
  have h := compare_mass hD hw (s:=s) (j:=j) 0 (raceError_meas D s w L j) inter_subset_left
    (L:=fun x => L+runnerMass D s w j x) hl (fun _ hx => add_nonneg hL (mass_nn hw hx _ _ _)) (by
      intro i hi x hx
      refine ⟨L+runnerMass D (s.erase i) w j x,add_nonneg hL (mass_nn hw hx _ _ _),?_⟩
      intro y hy
      dsimp only
      rw [refresh_mass hi]
      refine ⟨by linarith only [runner_nonneg hw (refresh_positive hx hy i) D j i],?_⟩
      intro he
      have hu := he.2
      change 1-L ≤ runnerMass D s w j (Function.update x i y) at hu
      rw [refresh_mass hi] at hu
      linarith only [hu])
  simp only [pow_zero,one_mul,Nat.zero_add,pow_one,mul_add] at h
  have hm₀ : IntegrableOn (runnerMass D s w j) E clocks := by
    simpa only [pow_zero,one_mul] using (mass_integrable hw s D j 0).mono_set
      (show E ⊆ W from inter_subset_left)
  have he : (1-L)*clocks.real E ≤ ∫ x in E, runnerMass D s w j x ∂clocks := by
    rw [mul_comm,← smul_eq_mul,←setIntegral_const]
    exact setIntegral_mono_on (integrable_const _) hm₀ (raceError_meas _ _ _ _ _)
      (fun x hx => hx.2)
  apply (he.trans h).trans
  rw [integral_add (ht.mul_const _) hm,integral_mul_const,mul_comm _ L]
  apply mul_le_mul_of_nonneg_left (add_le_add le_rfl (time_mass_bound hD hw _ _))
  exact div_nonneg (Finset.sum_nonneg (fun i _ => (hw i).le)) (Nat.cast_nonneg _)

end KacChapterSeven
