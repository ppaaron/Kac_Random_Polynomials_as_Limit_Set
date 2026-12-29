import KacChapterSeven.RunnerCompare

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem compare_mass {D : ℕ} (hD : 0 < D) {w : Path} (hw : ∀ i, 0 < w i)
    {s : Finset ℕ} {j : ℕ} (k : ℕ)
    {E : Set Path} (hE : MeasurableSet E) (hsub : E ⊆ raceWin s w j)
    {L : Path → ℝ} (hL : IntegrableOn (fun x => raceTime w j x ^ (k+1) * L x)
      (raceWin s w j) clocks)
    (hpos : ∀ x : Path, (∀ i, 0 < x i) → 0 ≤ L x)
    (hparam : ∀ i ∈ s.erase j, ∀ x : Path, (∀ k, 0 < x k) → ∃ l : ℝ, 0 ≤ l ∧
       ∀ y > 0, l ≤ L (Function.update x i y) ∧
       (Function.update x i y ∈ E → 1-l ≤ runner D w j i (Function.update x i y))) :
    (∫ x in E, raceTime w j x ^ k * runnerMass D s w j x ∂clocks) ≤
      ((∑ i ∈ s, w i) / D) * ∫ x in raceWin s w j, raceTime w j x ^ (k+1) * L x ∂clocks := by
  have hi (i : ℕ) (hi : i ∈ s.erase j) : Integrable
      (fun x => raceTime w j x^k * runner D w j i x) (clocks.restrict E) :=
    (runner_integrable hw hi _ _).mono_set hsub
  simp only [runnerMass,Finset.mul_sum,integral_finset_sum (s.erase j) hi]
  apply (Finset.sum_le_sum (fun i h => compare_runner hD hw h k hE hsub hL (hparam i h))).trans
  rw [← Finset.sum_mul,←Finset.sum_div]
  apply mul_le_mul_of_nonneg_right
  · exact div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset j s) (fun i _ _ => (hw i).le)) (by positivity)
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae clocks_positive] with x hx
    exact mul_nonneg (pow_nonneg (div_pos (hx j) (hw j)).le _) (hpos x hx)

theorem time_mass_bound {D : ℕ} (hD : 0 < D) {w : Path} (hw : ∀ i, 0 < w i)
    (s : Finset ℕ) (j : ℕ) :
    (∫ x in raceWin s w j, raceTime w j x * runnerMass D s w j x ∂clocks) ≤
      ((∑ i ∈ s, w i) / D) * ∫ x in raceWin s w j, raceTime w j x ^ 2 ∂clocks := by
  have hl : IntegrableOn (fun x => raceTime w j x ^ (1+1) * 1) (raceWin s w j) clocks :=
    ((time_integrable w j (1+1)).mul_const 1).integrableOn
  have h := compare_mass hD hw (s:=s) (j:=j) 1 (raceWin_meas _ _ _) (Subset.refl _)
    (L:=fun _ => 1) hl (fun _ _ => zero_le_one) (by
      intro i _ x hx
      refine ⟨1,zero_le_one,fun y hy => ⟨le_rfl,fun _ => ?_⟩⟩
      rw [sub_self]
      exact runner_nonneg hw (refresh_positive hx hy i) _ _ _)
  simpa only [pow_one,mul_one] using h

end KacChapterSeven
