import KacFiniteMomentLimitSet.FiniteMomentReduction

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem subsequence_limit_along_of_tendsto_sub_zero
    {A : Set ℕ} {x y : ℕ → ℝ} {c : ℝ}
    (hx : SubsequenceLimitAlong A x c)
    (hError : Tendsto (fun n => x n - y n) atTop (𝓝 0)) :
    SubsequenceLimitAlong A y c := by
  obtain ⟨φ, hφ, hA, hLim⟩ := hx
  refine ⟨φ, hφ, hA, ?_⟩
  have h := hLim.sub (hError.comp hφ.tendsto_atTop)
  simpa only [Function.comp_apply, sub_sub_cancel, sub_zero] using h

theorem frequently_near_of_subsequence_limit_along
    {A : Set ℕ} {x : ℕ → ℝ} {c δ : ℝ} (hδ : 0 < δ)
    (hSub : SubsequenceLimitAlong A x c) :
    ∃ᶠ n : ℕ in atTop, n ∈ A ∧ |x n - c| < δ := by
  obtain ⟨φ, hφ, hA, hLim⟩ := hSub
  have hNear : ∀ᶠ k : ℕ in atTop, |x (φ k) - c| < δ := by
    simpa only [Real.dist_eq, Function.comp_apply] using (Metric.tendsto_nhds.mp hLim) δ hδ
  apply frequently_atTop.mpr
  intro N
  obtain ⟨k, hk, hN⟩ := (hNear.and (hφ.tendsto_atTop.eventually (eventually_ge_atTop N))).exists
  exact ⟨φ k, hN, hA k, hk⟩

theorem subsequence_limit_along_of_frequently_near
    {A : Set ℕ} {x : ℕ → ℝ} {c : ℝ}
    (hFreq : ∀ δ > 0, ∃ᶠ n : ℕ in atTop, n ∈ A ∧ |x n - c| < δ) :
    SubsequenceLimitAlong A x c := by
  classical
  have hExists (k N : ℕ) : ∃ n : ℕ, N ≤ n ∧ n ∈ A ∧ |x n - c| < 1 / ((k : ℝ) + 1) :=
    frequently_atTop.mp (hFreq (1 / ((k : ℝ) + 1)) (by positivity)) N
  choose f hGe hA hNear using hExists
  let φ : ℕ → ℕ := Nat.rec (f 0 0) (fun k prev => f (k + 1) (prev + 1))
  have hSucc (k : ℕ) : φ k + 1 ≤ φ (k + 1) := hGe (k + 1) (φ k + 1)
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ (fun k => by have h := hSucc k; omega)
  have hSpec (k : ℕ) : φ k ∈ A ∧ |x (φ k) - c| < 1 / ((k : ℝ) + 1) := by
    cases k with
    | zero => exact ⟨hA 0 0, hNear 0 0⟩
    | succ k => exact ⟨hA (k + 1) (φ k + 1), hNear (k + 1) (φ k + 1)⟩
  refine ⟨φ, hφ, fun k => (hSpec k).1, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_lt_nhds hε)] with k hk
  rw [Real.dist_eq]
  exact (hSpec k).2.trans hk

end KacFiniteMomentLimitSet
