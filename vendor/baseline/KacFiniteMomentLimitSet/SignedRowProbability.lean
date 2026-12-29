import Mathlib

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Topology

namespace KacFiniteMomentLimitSet

def rowSign (b : Bool) : ℝ := if b then -1 else 1

theorem rowSign_abs (b : Bool) : |rowSign b| = 1 := by cases b <;> norm_num [rowSign]

theorem exists_rowSign {σ : ℝ} (hσ : |σ| = 1) : ∃ b : Bool, rowSign b = σ := by
  by_cases hσ₀ : 0 ≤ σ
  · refine ⟨false, ?_⟩
    have h : σ = 1 := by rwa [abs_of_nonneg hσ₀] at hσ
    simpa only [rowSign, Bool.false_eq_true, ↓reduceIte] using h.symm
  · refine ⟨true, ?_⟩
    have h : σ = -1 := by rw [abs_of_neg (lt_of_not_ge hσ₀)] at hσ; linarith only [hσ]
    simpa only [rowSign, ↓reduceIte] using h.symm

theorem signed_row_union_probability {Ω : Type*} [MeasurableSpace Ω]
    {R : Measure Ω} [IsProbabilityMeasure R] (E : ℝ → ℕ → Set Ω) (N : ℕ) (p : ℝ)
    (hRows : ∀ σ : ℝ, |σ| = 1 → ∀ n : ℕ, n < N → R.real (E σ n) ≤ p) :
    R.real {ω | ∃ σ : ℝ, |σ| = 1 ∧ ∃ n : ℕ, n < N ∧ ω ∈ E σ n} ≤ 2 * (N : ℝ) * p := by
  classical
  let F (i : Bool × Fin N) : Set Ω := E (rowSign i.1) i.2.val
  have hSub : {ω | ∃ σ : ℝ, |σ| = 1 ∧ ∃ n : ℕ, n < N ∧ ω ∈ E σ n} ⊆ ⋃ i, F i := by
    rintro ω ⟨σ, hσ, n, hn, hω⟩
    obtain ⟨b, hb⟩ := exists_rowSign hσ
    refine mem_iUnion.mpr ⟨(b, ⟨n, hn⟩), ?_⟩
    simpa only [F, hb] using hω
  calc
    _ ≤ R.real (⋃ i, F i) := measureReal_mono hSub
    _ ≤ ∑ i, R.real (F i) := measureReal_iUnion_fintype_le F
    _ ≤ ∑ _ : Bool × Fin N, p := Finset.sum_le_sum (fun i _ => hRows _ (rowSign_abs _) _ i.2.isLt)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]

theorem eventually_signed_rows_exponential_budget (E : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, (N : ℝ) + 1 ≤ 4 * Real.exp T →
      2 * (N : ℝ) * Real.exp (-((E + 2) * T)) ≤ Real.exp (-E * T) := by
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (8 : ℝ))] with T hT
  intro N hN
  calc
    _ ≤ (8 * Real.exp T) * Real.exp (-((E + 2) * T)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hN]) (Real.exp_pos _).le
    _ = 8 * Real.exp (-((E + 1) * T)) := by rw [show -((E + 1) * T) = T + -((E + 2) * T) by ring, Real.exp_add]; ring
    _ ≤ Real.exp T * Real.exp (-((E + 1) * T)) := mul_le_mul_of_nonneg_right hT (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end KacFiniteMomentLimitSet
