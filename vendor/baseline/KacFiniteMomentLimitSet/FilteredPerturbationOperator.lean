import KacFiniteMomentLimitSet.FilteredComplexCoefficientAnalytic
import KacFiniteMomentLimitSet.RealTubeCells

set_option autoImplicit false

open Polynomial Set Metric Finset

namespace KacFiniteMomentLimitSet

theorem closedRealTube_disk_subset {a b r ρ R : ℝ} {z : ℂ}
    (hz : z ∈ closedRealTube a b r) (hBudget : R + r ≤ ρ) :
    closedBall z R ⊆ closedRealTube a b ρ := by
  obtain ⟨x, hx, hDist⟩ := hz
  intro w hw
  refine ⟨x, hx, ?_⟩
  have hTriangle : ‖w - (x : ℂ)‖ ≤ ‖w - z‖ + ‖z - (x : ℂ)‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (w - z) (z - (x : ℂ))
  exact (hTriangle.trans (add_le_add (mem_closedBall_iff_norm.mp hw) hDist)).trans hBudget

theorem analytic_tube_iteratedDeriv_bound {a b r ρ η : ℝ} {H : ℂ → ℂ}
    (hρ : 0 < ρ) (hBudget : ρ / 2 + r ≤ ρ)
    (hH : AnalyticOnNhd ℂ H (closedRealTube a b ρ))
    (hBound : ∀ z ∈ closedRealTube a b ρ, ‖H z‖ ≤ η)
    (q : ℕ) {z : ℂ} (hz : z ∈ closedRealTube a b r) :
    ‖iteratedDeriv q H z‖ ≤ (q.factorial : ℝ) * η / (ρ / 2) ^ q := by
  have hSubset := closedRealTube_disk_subset hz hBudget
  have hPath := hH.mono hSubset
  have hDiff : DiffContOnCl ℂ H (ball z (ρ / 2)) := by
    apply DifferentiableOn.diffContOnCl
    simpa only [closure_ball z (by positivity : (ρ / 2) ≠ 0)] using hPath.differentiableOn
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le q (by positivity) hDiff
    (fun w hw => hBound w (hSubset (sphere_subset_closedBall hw)))

noncomputable def filteredJetPerturbation (k : ℕ) (P : ℝ[X]) (H : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ q : Fin (k + 1), filteredComplexJetCoefficient k P q.val z * iteratedDeriv q.val H z

theorem filtered_perturbation_operator_uniform_bound (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ ρ / 4 ∧ 0 < C ∧
      ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k → ∀ a b : ℝ, 2 ≤ a →
      ∀ H : ℂ → ℂ, AnalyticOnNhd ℂ H (closedRealTube a b ρ) →
      ∀ η : ℝ, 0 ≤ η → (∀ z ∈ closedRealTube a b ρ, ‖H z‖ ≤ η) →
        AnalyticOnNhd ℂ (filteredJetPerturbation k P H) (closedRealTube a b r) ∧
          ∀ z ∈ closedRealTube a b r, ‖filteredJetPerturbation k P H z‖ ≤ C * η := by
  obtain ⟨rB, B, hrB, _, hB, hCoeff⟩ := filteredComplexJetCoefficient_uniform_bound k
  obtain ⟨rA, hrA, _, hAnalytic, _⟩ := filteredComplexJetCoefficient_uniform_derivatives k
  let r : ℝ := min (ρ / 4) (min rB rA)
  have hr : 0 < r := lt_min (by positivity) (lt_min hrB hrA)
  have hrρ : r ≤ ρ / 4 := min_le_left _ _
  have hrB' : r ≤ rB := (min_le_right _ _).trans (min_le_left _ _)
  have hrA' : r ≤ rA := (min_le_right _ _).trans (min_le_right _ _)
  let C : ℝ := ∑ q : Fin (k + 1), B * (q.val.factorial : ℝ) / (ρ / 2) ^ q.val
  have hC : 0 < C := sum_pos (fun q _ => by positivity) (by simp)
  refine ⟨r, C, hr, hrρ, hC, ?_⟩
  intro P hP hDegree a b ha H hH η hη hHBound
  have hBudget : ρ / 2 + r ≤ ρ := by linarith only [hrρ, hρ]
  have hTube : closedRealTube a b r ⊆ closedRealTube a b ρ := by
    rintro z ⟨u, hu, hz⟩
    exact ⟨u, hu, hz.trans (by linarith only [hrρ, hρ])⟩
  constructor
  · intro z hz
    obtain ⟨u, hu, hzu⟩ := hz
    have hu₂ : 2 ≤ u := ha.trans hu.1
    apply univ.analyticAt_fun_sum
    intro q _
    have hJet : AnalyticAt ℂ (iteratedDeriv q.val H) z := by
      have hAt := hH z (hTube ⟨u, hu, hzu⟩)
      induction q.val with
      | zero => simpa only [iteratedDeriv_zero] using hAt
      | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
    exact (hAnalytic P hP hDegree u hu₂ q.val z (hzu.trans hrA')).mul hJet
  · intro z hz
    obtain ⟨u, hu, hzu⟩ := hz
    have hu₂ : 2 ≤ u := ha.trans hu.1
    have hTerm (q : Fin (k + 1)) :
        ‖filteredComplexJetCoefficient k P q.val z * iteratedDeriv q.val H z‖ ≤
          (B * (q.val.factorial : ℝ) / (ρ / 2) ^ q.val) * η := by
      rw [norm_mul]
      have hOne := hCoeff P hP hDegree u hu₂ q.val (by omega) z (hzu.trans hrB')
      have hTwo := analytic_tube_iteratedDeriv_bound hρ hBudget hH hHBound q.val ⟨u, hu, hzu⟩
      exact (mul_le_mul hOne hTwo (norm_nonneg _) hB.le).trans_eq (by ring)
    exact (norm_sum_le _ _).trans (by simpa only [C, sum_mul] using sum_le_sum (fun q _ => hTerm q))

end KacFiniteMomentLimitSet
