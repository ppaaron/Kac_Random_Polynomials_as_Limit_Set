import KacFiniteMomentLimitSet.SharedFiniteMomentCoupling
import KacLimitSet2611.IndependentLocalMGFTail

set_option autoImplicit false

/-! Uniform interval control for independent finite coupling block errors.
The probability bound is simultaneous over all interval endpoints and
does not assume independence of the interval events. -/

open MeasureTheory ProbabilityTheory Finset Set KacLimitSet2611
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def blockIntervalThreshold (A s u : ℝ) (d a b : ℕ) : ℝ :=
  2 * (Real.sqrt (((b - a : ℕ) : ℝ) * (A * (d : ℝ) ^ (1 - s)) * u) + 32 * Real.sqrt (d : ℝ) * u)

theorem independent_block_error_interval_tail
    {Ω : Type*} [MeasurableSpace Ω] {R : Measure Ω} [IsProbabilityMeasure R]
    {E : ℕ → Ω → ℝ} (hE : ∀ k, Measurable (E k)) (hInd : iIndepFun E R)
    {A s u : ℝ} {d : ℕ} (hA : 0 ≤ A) (hd : 0 < d) (hu : 0 < u)
    (hMgf : ∀ (k : ℕ) (t : ℝ), |t| ≤ (1 / 32 : ℝ) / Real.sqrt (d : ℝ) →
      Integrable (fun ω => Real.exp (t * E k ω)) R ∧
        mgf (E k) R t ≤ Real.exp (t ^ 2 * (A * (d : ℝ) ^ (1 - s)))) (a b : ℕ) :
    R.real {ω | blockIntervalThreshold A s u d a b < |∑ k ∈ Finset.Ico a b, E k ω|} ≤ 2 * Real.exp (-u) := by
  let r := (1 / 32 : ℝ) / Real.sqrt (d : ℝ)
  let V := A * (d : ℝ) ^ (1 - s)
  let v := ((b - a : ℕ) : ℝ) * V
  have hRoot : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hr : 0 < r := by dsimp [r]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hSum : (∑ _k ∈ Finset.Ico a b, V) ≤ v := by
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, v, le_refl]
  have h := measureReal_abs_independent_sum_gt_le_of_local_mgf hE hInd (Finset.Ico a b)
    (fun _ => V) hr hu hv hSum (fun t ht k _ => hMgf k t ht)
  have hRecip : u / r = 32 * Real.sqrt (d : ℝ) * u := by dsimp [r]; field_simp
  simpa only [blockIntervalThreshold, v, V, hRecip] using h

theorem all_block_error_intervals_tail
    {Ω : Type*} [MeasurableSpace Ω] {R : Measure Ω} [IsProbabilityMeasure R]
    {E : ℕ → Ω → ℝ} (hE : ∀ k, Measurable (E k)) (hInd : iIndepFun E R)
    {A s u : ℝ} {d : ℕ} (hA : 0 ≤ A) (hd : 0 < d) (hu : 0 < u)
    (hMgf : ∀ (k : ℕ) (t : ℝ), |t| ≤ (1 / 32 : ℝ) / Real.sqrt (d : ℝ) →
      Integrable (fun ω => Real.exp (t * E k ω)) R ∧
        mgf (E k) R t ≤ Real.exp (t ^ 2 * (A * (d : ℝ) ^ (1 - s)))) (N : ℕ) :
    R.real {ω | ∃ a ≤ N, ∃ b ≤ N,
      blockIntervalThreshold A s u d a b < |∑ k ∈ Finset.Ico a b, E k ω|} ≤
        2 * ((N : ℝ) + 1) ^ 2 * Real.exp (-u) := by
  let F (z : Fin (N + 1) × Fin (N + 1)) :=
    {ω | blockIntervalThreshold A s u d z.1 z.2 < |∑ k ∈ Finset.Ico z.1.val z.2.val, E k ω|}
  have hEq : {ω | ∃ a ≤ N, ∃ b ≤ N,
      blockIntervalThreshold A s u d a b < |∑ k ∈ Finset.Ico a b, E k ω|} = ⋃ z, F z := by
    ext ω
    constructor
    · rintro ⟨a, ha, b, hb, hBad⟩
      exact mem_iUnion.mpr ⟨(⟨a, by omega⟩, ⟨b, by omega⟩), hBad⟩
    · intro hBad
      obtain ⟨z, hz⟩ := mem_iUnion.mp hBad
      exact ⟨z.1, by omega, z.2, by omega, hz⟩
  rw [hEq]
  calc
    _ ≤ ∑ z, R.real (F z) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _z : Fin (N + 1) × Fin (N + 1), 2 * Real.exp (-u) :=
      Finset.sum_le_sum (fun z _ => independent_block_error_interval_tail hE hInd hA hd hu hMgf z.1 z.2)
    _ = _ := by simp [Nat.cast_add, Nat.cast_one]; ring

theorem all_block_error_intervals_polynomial_tail
    {Ω : Type*} [MeasurableSpace Ω] {R : Measure Ω} [IsProbabilityMeasure R]
    {E : ℕ → Ω → ℝ} (hE : ∀ k, Measurable (E k)) (hInd : iIndepFun E R)
    {A s D : ℝ} {d K N : ℕ} (hA : 0 ≤ A) (hd : 0 < d) (hD : 0 < D) (hK : 2 ≤ K) (hN : N ≤ 2 * K)
    (hMgf : ∀ (k : ℕ) (t : ℝ), |t| ≤ (1 / 32 : ℝ) / Real.sqrt (d : ℝ) →
      Integrable (fun ω => Real.exp (t * E k ω)) R ∧
        mgf (E k) R t ≤ Real.exp (t ^ 2 * (A * (d : ℝ) ^ (1 - s)))) :
    R.real {ω | ∃ a ≤ N, ∃ b ≤ N,
      blockIntervalThreshold A s ((D + 2) * Real.log (K : ℝ)) d a b < |∑ k ∈ Finset.Ico a b, E k ω|} ≤
        18 * Real.exp (-D * Real.log (K : ℝ)) := by
  have hK₀ : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hK₁ : 1 ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  have hLog : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have hu : 0 < (D + 2) * Real.log (K : ℝ) := mul_pos (by linarith) hLog
  have hN₀ : (N : ℝ) + 1 ≤ 3 * (K : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr hN
    push_cast at h
    linarith
  have hSq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1) hN₀ 2
  refine (all_block_error_intervals_tail hE hInd hA hd hu hMgf N).trans ?_
  calc
    _ ≤ 2 * (3 * (K : ℝ)) ^ 2 * Real.exp (-((D + 2) * Real.log (K : ℝ))) := by
      gcongr
    _ = 18 * (Real.exp (2 * Real.log (K : ℝ)) * Real.exp (-((D + 2) * Real.log (K : ℝ)))) := by
      rw [show Real.exp (2 * Real.log (K : ℝ)) = (K : ℝ) ^ 2 by
        rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hK₀]]
      ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

end KacFiniteMomentLimitSet
