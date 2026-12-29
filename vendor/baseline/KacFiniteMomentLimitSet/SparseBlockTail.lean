import KacFiniteMomentLimitSet.SparseCountExponential

set_option autoImplicit false

/-! Uniform block sparsity in the shared representation (B.55). Chernoff
with a logarithmic parameter gives a direct alternative to factorial moments.
No independence between rows is used. -/

open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped BigOperators

namespace KacFiniteMomentLimitSet

noncomputable def sparseMomentConstant (ν : Measure ℝ) (p : ℝ) : ℝ :=
  (1 + 1 / tailExponent p) * ∫ x : ℝ, |x| ^ p ∂ν

theorem sparseMomentConstant_nonneg (ν : Measure ℝ) {p : ℝ} (hp : 2 < p) :
    0 ≤ sparseMomentConstant ν p := by
  unfold sparseMomentConstant
  have hγ := tailExponent_pos hp
  exact mul_nonneg (by positivity)
    (integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg x) p))

theorem retained_count_logarithmic_chernoff
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {m : ℕ} (hm : 0 < m)
    {p t : ℝ} (hp : 2 < p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν) (n : ℕ) :
    (KacLimitSet2611.iidCoefficientMeasure ν).real {ξ | t ≤ ((retainedSupport m p n ξ).card : ℝ)} ≤
      Real.exp (sparseMomentConstant ν p - tailExponent p / 2 * t * Real.log (m : ℝ)) := by
  let θ := tailExponent p / 2 * Real.log (m : ℝ)
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hγ := tailExponent_pos hp
  have hθ : 0 ≤ θ := mul_nonneg (by positivity) (Real.log_nonneg hm₁)
  have hMgf := retained_count_exponential_bound hm hp hθ hM n
  have hTail := measure_ge_le_exp_mul_mgf (X := fun ξ => ((retainedSupport m p n ξ).card : ℝ))
    (μ := KacLimitSet2611.iidCoefficientMeasure ν) t hθ hMgf.1
  have hE : Real.exp θ * (m : ℝ) ^ (-tailExponent p) ≤ 1 := by
    rw [show Real.exp θ = (m : ℝ) ^ (tailExponent p / 2) by
      rw [Real.rpow_def_of_pos hm₀]; congr 1; ring,
      ← Real.rpow_add hm₀]
    apply Real.rpow_le_one_of_one_le_of_nonpos hm₁
    linarith [tailExponent_pos hp]
  have hExp : (Real.exp θ - 1) * sparseMomentConstant ν p * (m : ℝ) ^ (-tailExponent p) ≤
      sparseMomentConstant ν p := by
    have hC := sparseMomentConstant_nonneg ν hp
    have hP := Real.rpow_pos_of_pos hm₀ (-tailExponent p)
    nlinarith only [mul_le_mul_of_nonneg_left hE hC, mul_nonneg hC hP.le]
  calc
    _ ≤ Real.exp (-θ * t) * mgf (fun ξ => ((retainedSupport m p n ξ).card : ℝ))
        (KacLimitSet2611.iidCoefficientMeasure ν) θ := hTail
    _ ≤ Real.exp (-θ * t) * Real.exp ((Real.exp θ - 1) * sparseMomentConstant ν p *
        (m : ℝ) ^ (-tailExponent p)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      convert hMgf.2 using 1 <;> dsimp [sparseMomentConstant] <;> ring
    _ ≤ Real.exp (-θ * t) * Real.exp (sparseMomentConstant ν p) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [θ]; ring

theorem finite_block_retained_support_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {m : ℕ} (hm : 0 < m)
    {p : ℝ} (hp : 2 < p) (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (S : Finset ℕ) (t : ℝ) :
    (KacLimitSet2611.iidCoefficientMeasure ν).real
      {ξ | ∃ n ∈ S, t ≤ ((retainedSupport m p n ξ).card : ℝ)} ≤
        (S.card : ℝ) * Real.exp (sparseMomentConstant ν p - tailExponent p / 2 * t * Real.log (m : ℝ)) := by
  have hEq : {ξ | ∃ n ∈ S, t ≤ ((retainedSupport m p n ξ).card : ℝ)} =
      ⋃ n : S, {ξ | t ≤ ((retainedSupport m p n ξ).card : ℝ)} := by ext ξ; simp
  rw [hEq]
  calc
    _ ≤ ∑ n : S, (KacLimitSet2611.iidCoefficientMeasure ν).real
        {ξ | t ≤ ((retainedSupport m p n ξ).card : ℝ)} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _n : S, Real.exp (sparseMomentConstant ν p - tailExponent p / 2 * t * Real.log (m : ℝ)) :=
      Finset.sum_le_sum (fun n _ => retained_count_logarithmic_chernoff hm hp hM n)
    _ = _ := by simp

theorem block_retained_support_power_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p D : ℝ}
    (hp : 2 < p) (hD : 0 < D) (hM : Integrable (fun x : ℝ => |x| ^ p) ν) :
    ∃ A : ℝ, 0 < A ∧ ∀ (K m : ℕ) (q : ℝ), 0 < K → 0 < m →
      Real.log (K : ℝ) ≤ q * Real.log (m : ℝ) →
      (KacLimitSet2611.iidCoefficientMeasure ν).real
        {ξ | ∃ n ∈ Finset.Ico K (2 * K), A * q ≤ ((retainedSupport m p n ξ).card : ℝ)} ≤
          Real.exp (sparseMomentConstant ν p) * Real.exp (-D * Real.log (K : ℝ)) := by
  let A := 2 * (D + 1) / tailExponent p
  have hA : 0 < A := div_pos (by positivity) (tailExponent_pos hp)
  have hGA : tailExponent p / 2 * A = D + 1 := by
    dsimp [A]
    field_simp [(tailExponent_pos hp).ne']
    <;> ring
  refine ⟨A, hA, ?_⟩
  intro K m q hK hm hScale
  have hK₀ : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hCard : (Finset.Ico K (2 * K)).card = K := by rw [Nat.card_Ico]; omega
  have hTail := finite_block_retained_support_tail hm hp hM (Finset.Ico K (2 * K)) (A * q)
  rw [hCard] at hTail
  refine hTail.trans ?_
  rw [show (K : ℝ) * Real.exp (sparseMomentConstant ν p - tailExponent p / 2 * (A * q) * Real.log (m : ℝ)) =
    Real.exp (Real.log (K : ℝ) + sparseMomentConstant ν p - tailExponent p / 2 * (A * q) * Real.log (m : ℝ)) by
      rw [show Real.log (K : ℝ) + sparseMomentConstant ν p - tailExponent p / 2 * (A * q) * Real.log (m : ℝ) =
        Real.log (K : ℝ) + (sparseMomentConstant ν p - tailExponent p / 2 * (A * q) * Real.log (m : ℝ)) by ring,
        Real.exp_add, Real.exp_log hK₀], ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hMul := mul_le_mul_of_nonneg_left hScale (show 0 ≤ D + 1 by linarith)
  have hAlgebra : tailExponent p / 2 * (A * q) * Real.log (m : ℝ) =
      (D + 1) * (q * Real.log (m : ℝ)) := by
    calc
      _ = (tailExponent p / 2 * A) * (q * Real.log (m : ℝ)) := by ring
      _ = _ := by rw [hGA]
  rw [hAlgebra]
  linarith

theorem ae_dyadic_retained_support_bound
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {p : ℝ} (hp : 2 < p)
    (hM : Integrable (fun x : ℝ => |x| ^ p) ν)
    (m : ℕ → ℕ) (q : ℕ → ℝ) (hm : ∀ b, 0 < m b)
    (hScale : ∀ b, Real.log ((2 ^ b : ℕ) : ℝ) ≤ q b * Real.log (m b : ℝ)) :
    ∃ A : ℝ, 0 < A ∧ ∀ᵐ ξ ∂KacLimitSet2611.iidCoefficientMeasure ν,
      ∀ᶠ b : ℕ in atTop, ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b),
        ((retainedSupport (m b) p n ξ).card : ℝ) < A * q b := by
  obtain ⟨A, hA, hTail⟩ := block_retained_support_power_tail hp zero_lt_one hM
  let P := KacLimitSet2611.iidCoefficientMeasure ν
  let E (b : ℕ) := {ξ | ∃ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b), A * q b ≤ ((retainedSupport (m b) p n ξ).card : ℝ)}
  have hBound (b : ℕ) : P.real (E b) ≤ Real.exp (sparseMomentConstant ν p) * (1 / 2 : ℝ) ^ b := by
    have h := hTail (2 ^ b) (m b) (q b) (by positivity) (hm b) (hScale b)
    have hExp : Real.exp (-(1 : ℝ) * Real.log ((2 ^ b : ℕ) : ℝ)) = (1 / 2 : ℝ) ^ b := by
      rw [neg_one_mul, Real.exp_neg, Real.exp_log (by positivity), Nat.cast_pow, ← inv_pow]
      norm_num
    simpa only [hExp] using h
  have hs : Summable (fun b => P.real (E b)) :=
    ((summable_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).mul_left
      (Real.exp (sparseMomentConstant ν p))).of_nonneg_of_le (fun _ => measureReal_nonneg) hBound
  refine ⟨A, hA, ?_⟩
  filter_upwards [KacLimitSet2611.ae_eventually_notMem_of_summable_measureReal hs] with ξ hξ
  filter_upwards [hξ] with b hb n hn
  exact lt_of_not_ge (fun h => hb ⟨n, hn, h⟩)

end KacFiniteMomentLimitSet
