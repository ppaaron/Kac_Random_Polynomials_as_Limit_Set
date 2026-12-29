import KacFiniteMomentLimitSet.StretchedExponential
import KacFiniteMomentLimitSet.SparseBlockTail
import KacFiniteMomentLimitSet.SelectedSparseRows

set_option autoImplicit false

/-! Actual integer block scale m = ceil(exp(T/q)) from (B.52), its
logarithmic lower bound, and summability of the single-row outlier rate
for slowly growing q. A sqrt(T) upper bound already suffices here. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace KacFiniteMomentLimitSet

noncomputable def sparseBlockScale (T q : ℝ) : ℕ := ⌈Real.exp (T / q)⌉₊

theorem sparseBlockScale_pos (T q : ℝ) : 0 < sparseBlockScale T q :=
  Nat.ceil_pos.mpr (Real.exp_pos _)

theorem sparseBlockScale_log_lower (T q : ℝ) :
    T / q ≤ Real.log (sparseBlockScale T q : ℝ) := by
  have h := Real.log_le_log (Real.exp_pos (T / q)) (Nat.le_ceil (Real.exp (T / q)))
  rwa [Real.log_exp] at h

theorem sparseBlockScale_log_budget (T : ℝ) {q : ℝ} (hq : 0 < q) :
    T ≤ q * Real.log (sparseBlockScale T q : ℝ) := by
  have h := mul_le_mul_of_nonneg_left (sparseBlockScale_log_lower T q) hq.le
  simpa only [mul_div_cancel₀ T hq.ne'] using h

theorem sparseBlockScale_log_sqrt_lower {T q : ℝ} (hT : 0 ≤ T) (hq : 0 < q)
    (hqT : q ≤ Real.sqrt T) :
    Real.sqrt T ≤ Real.log (sparseBlockScale T q : ℝ) := by
  have hProd : Real.sqrt T * q ≤ T := by
    have h := mul_le_mul_of_nonneg_left hqT (Real.sqrt_nonneg T)
    nlinarith only [h, Real.sq_sqrt hT]
  exact ((le_div_iff₀ hq).mpr hProd).trans (sparseBlockScale_log_lower T q)

noncomputable def dyadicSparseScale (q : ℕ → ℝ) (b : ℕ) : ℕ :=
  sparseBlockScale (Real.log ((2 ^ b : ℕ) : ℝ)) (q b)

theorem dyadicSparseScale_pos (q : ℕ → ℝ) (b : ℕ) : 0 < dyadicSparseScale q b := sparseBlockScale_pos _ _

theorem summable_dyadic_sparse_rate {γ : ℝ} (hγ : 0 < γ) (q : ℕ → ℝ)
    (hq : ∀ b, 0 < q b)
    (hqSmall : ∀ᶠ b : ℕ in atTop, q b ≤ Real.sqrt (Real.log ((2 ^ b : ℕ) : ℝ))) :
    Summable (fun b => (dyadicSparseScale q b : ℝ) ^ (-γ)) := by
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < γ * Real.sqrt (Real.log 2) := mul_pos hγ (Real.sqrt_pos.mpr hLog2)
  apply (summable_exp_neg_sqrt_nat hC).of_norm_bounded_eventually_nat
  filter_upwards [hqSmall] with b hb
  let T := Real.log ((2 ^ b : ℕ) : ℝ)
  have hT : 0 ≤ T := Real.log_nonneg (by exact_mod_cast Nat.one_le_pow b 2 (by norm_num))
  have hLower := sparseBlockScale_log_sqrt_lower hT (hq b) hb
  have hm : 0 < (dyadicSparseScale q b : ℝ) := Nat.cast_pos.mpr (dyadicSparseScale_pos q b)
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hm _), Real.rpow_def_of_pos hm]
  apply Real.exp_le_exp.mpr
  have hTValue : T = (b : ℝ) * Real.log 2 := by dsimp [T]; rw [Nat.cast_pow, Real.log_pow]; norm_num
  have hSqrt : Real.sqrt T = Real.sqrt (b : ℝ) * Real.sqrt (Real.log 2) := by
    rw [hTValue, Real.sqrt_mul (Nat.cast_nonneg b)]
  rw [hSqrt] at hLower
  change Real.sqrt (b : ℝ) * Real.sqrt (Real.log 2) ≤ Real.log (dyadicSparseScale q b : ℝ) at hLower
  nlinarith only [mul_le_mul_of_nonneg_left hLower hγ.le]

theorem ae_actual_block_retained_support_bound
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 < p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν) (q : ℕ → ℝ) (hq : ∀ b, 0 < q b) :
    ∃ A : ℝ, 0 < A ∧ ∀ᵐ ξ ∂KacLimitSet2611.iidCoefficientMeasure ν,
      ∀ᶠ b : ℕ in atTop, ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
        ((retainedSupport (dyadicSparseScale q b) p n ξ).card : ℝ) < A * q b := by
  exact ae_dyadic_retained_support_bound hp hM (dyadicSparseScale q) q
    (dyadicSparseScale_pos q) (fun b => sparseBlockScale_log_budget _ (hq b))

theorem ae_no_selected_retained_support_actual_scale
    {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {ι : ℕ → Type*} [∀ b, Fintype (ι b)]
    (X : Ω → ℕ → ℝ) (hX : MeasurePreserving X P (KacLimitSet2611.iidCoefficientMeasure ν))
    (G : ℕ → Ω → Γ) (hG : ∀ b, Measurable (G b))
    (q : ℕ → ℝ) (hq : ∀ b, 0 < q b)
    (hqSmall : ∀ᶠ b : ℕ in atTop, q b ≤ Real.sqrt (Real.log ((2 ^ b : ℕ) : ℝ)))
    {p : ℝ} (hp : 2 < p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (hData : ∀ b, IndepFun
      (fun ω => fun j => revealedCoefficient ((dyadicSparseScale q b : ℝ) ^ (2 / (p + 2))) (X ω j)) (G b) P)
    (select : (b : ℕ) → Γ → ι b) (hSelect : ∀ b i, MeasurableSet {g | select b g = i})
    (degree : (b : ℕ) → ι b → ℕ) :
    ∀ᵐ ω ∂P, ∀ᶠ b : ℕ in atTop,
      ¬(retainedSupport (dyadicSparseScale q b) p (degree b (select b (G b ω))) (X ω)).Nonempty :=
  ae_eventually_no_selected_retained_support X hX G hG (dyadicSparseScale q) (dyadicSparseScale_pos q)
    hp hM hData select hSelect degree (summable_dyadic_sparse_rate (tailExponent_pos hp) q hq hqSmall)

end KacFiniteMomentLimitSet
