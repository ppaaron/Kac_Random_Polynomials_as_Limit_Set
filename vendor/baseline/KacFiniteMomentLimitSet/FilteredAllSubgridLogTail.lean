import KacFiniteMomentLimitSet.FilteredSubgridLogTail
import KacFiniteMomentLimitSet.SublinearGridEntropy

set_option autoImplicit false

open Polynomial MeasureTheory ProbabilityTheory KacLimitSet2611 Finset Filter Set
open scoped Topology

namespace KacFiniteMomentLimitSet

noncomputable def selectedGridLogCost {N : ℕ} (P : ℝ[X]) (u₀ b : ℝ)
    (f : Fin N → (ℕ → ℝ) → ℝ) (S : Finset (Fin N)) (sample : ℕ → ℝ) : ℝ :=
  ∑ i : Fin S.card, Real.log (2 * (1 + f (S.orderEmbOfFin rfl i) sample) /
    |filteredGaussianProcess P (u₀ + b * ((S.orderEmbOfFin rfl i).val : ℝ)) sample|)

theorem filteredGaussian_all_small_subgrid_log_tail (k : ℕ) {κ C G M b : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hC : 0 < C) (hG : 0 < G) (hM : 0 ≤ M)
    (hb : 0 < b) (hb₁ : b ≤ 1) (D : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, (N : ℝ) ≤ G * (1 + T) →
      ∀ P : ℝ[X], P ≠ 0 → P.natDegree ≤ k → ∀ u₀ : ℝ, 2 ≤ u₀ →
      ∀ f : Fin N → (ℕ → ℝ) → ℝ, (∀ i sample, 0 ≤ f i sample) →
      (∀ i, ∀ n : ℕ, Integrable (fun sample => f i sample ^ n) gaussianCoefficientMeasure ∧
        (∫ sample, f i sample ^ n ∂gaussianCoefficientMeasure) ≤ M * (4 : ℝ) ^ n * (n.factorial : ℝ)) →
      gaussianCoefficientMeasure.real {sample | ∃ S : Finset (Fin N), 0 < S.card ∧
        (S.card : ℝ) ≤ C * (1 + T ^ κ) ∧ 8 * (D + 2) * T ≤ selectedGridLogCost P u₀ b f S sample} ≤
          Real.exp (-D * T) := by
  classical
  have hTail := filteredGaussian_subgrid_log_ratio_tail k hκ hκ₁ hC hM hb hb₁ (D + 1)
  have hEntropy := eventually_small_grid_entropy hκ hκ₁ hC hG (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hTail, hEntropy, eventually_ge_atTop (1 : ℝ)] with T hTail hEntropy hT
  intro N hN P hP hDegree u₀ hu₀ f hf hMoment
  let q : ℕ := ⌊C * (1 + T ^ κ)⌋₊
  let Q : Finset (Finset (Fin N)) := univ.powerset.filter (fun S => S.card ≤ q)
  have hFloor : (q : ℝ) ≤ C * (1 + T ^ κ) :=
    Nat.floor_le (mul_nonneg hC.le (by positivity))
  have hCard : (Q.card : ℝ) ≤ Real.exp T := by
    have hBoundNat : Q.card ≤ (q + 1) * (N + 1) ^ q := by
      simpa only [Q, card_univ, Fintype.card_fin] using small_powerset_card_bound (univ : Finset (Fin N)) q
    have hBound : (Q.card : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) ^ q) := by exact_mod_cast hBoundNat
    exact hBound.trans (by simpa only [one_mul] using hEntropy N q hN hFloor)
  let E (S : Finset (Fin N)) : Set (ℕ → ℝ) :=
    {sample | 0 < S.card ∧ 8 * (D + 2) * T ≤ selectedGridLogCost P u₀ b f S sample}
  have hOne (S : Finset (Fin N)) (hS : S ∈ Q) :
      gaussianCoefficientMeasure.real (E S) ≤ Real.exp (-(D + 1) * T) := by
    by_cases hs : 0 < S.card
    · let e : Fin S.card → Fin N := S.orderEmbOfFin rfl
      have he : Function.Injective e := (S.orderEmbOfFin rfl).injective
      have hsBound : (S.card : ℝ) ≤ C * (1 + T ^ κ) :=
        (Nat.cast_le.mpr (mem_filter.mp hS).2).trans hFloor
      have h := hTail N S.card hs hsBound e he P hP hDegree u₀ hu₀
        (fun i => f (e i)) (fun i sample => hf (e i) sample) (fun i n => hMoment (e i) n)
      have hSet : E S = {sample | 8 * ((D + 1) + 1) * T ≤ selectedGridLogCost P u₀ b f S sample} := by
        ext sample
        simp only [E, mem_setOf_eq, hs, true_and]
        congr 2
        ring
      rw [hSet]
      exact h
    · have hEmpty : E S = ∅ := by ext sample; simp only [E, mem_setOf_eq, hs, false_and, mem_empty_iff_false]
      rw [hEmpty, measureReal_empty]
      exact (Real.exp_pos _).le
  have hSub : {sample | ∃ S : Finset (Fin N), 0 < S.card ∧
      (S.card : ℝ) ≤ C * (1 + T ^ κ) ∧ 8 * (D + 2) * T ≤ selectedGridLogCost P u₀ b f S sample} ⊆
      ⋃ S ∈ Q, E S := by
    rintro sample ⟨S, hs, hsBound, hCost⟩
    have hS : S ∈ Q := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), Nat.le_floor hsBound⟩
    exact mem_iUnion.mpr ⟨S, mem_iUnion.mpr ⟨hS, hs, hCost⟩⟩
  calc
    _ ≤ gaussianCoefficientMeasure.real (⋃ S ∈ Q, E S) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hSub)
    _ ≤ ∑ S ∈ Q, gaussianCoefficientMeasure.real (E S) := measureReal_biUnion_finset_le Q E
    _ ≤ ∑ _S ∈ Q, Real.exp (-(D + 1) * T) := sum_le_sum hOne
    _ = (Q.card : ℝ) * Real.exp (-(D + 1) * T) := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ Real.exp T * Real.exp (-(D + 1) * T) := mul_le_mul_of_nonneg_right hCard (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end KacFiniteMomentLimitSet
