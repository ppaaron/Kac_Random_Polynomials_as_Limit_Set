import KacFiniteMomentLimitSet.ComplexEulerAlgebra

set_option autoImplicit false

open Polynomial Finset Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

theorem complexTanhEulerIteration_zero (j : ℕ) (z : ℂ) :
    complexTanhEulerIteration j (fun _ => 0) z = 0 := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    have he : complexTanhEulerIteration j (fun _ => 0) = fun _ => 0 := funext ih
    rw [complexTanhEulerIteration, he]
    simp only [deriv_const, mul_zero]

theorem complexTanhEulerIteration_finset_sum {ι : Type*} (S : Finset ι) (j : ℕ)
    (f : ι → ℂ → ℂ) {z : ℂ} (hf : ∀ i ∈ S, AnalyticAt ℂ (f i) z)
    (hc : Complex.cosh z ≠ 0) :
    complexTanhEulerIteration j (fun w => ∑ i ∈ S, f i w) z =
      ∑ i ∈ S, complexTanhEulerIteration j (f i) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty, complexTanhEulerIteration_zero]
  | @insert i S hi ih =>
    have hFun : (fun w => ∑ l ∈ insert i S, f l w) =
        f i + (fun w => ∑ l ∈ S, f l w) := by
      funext w
      exact sum_insert hi
    rw [hFun, complexTanhEulerIteration_add j (hf i (mem_insert_self _ _))
      (S.analyticAt_fun_sum (fun l hl => hf l (mem_insert_of_mem hl))) hc,
      ih (fun l hl => hf l (mem_insert_of_mem hl)), sum_insert hi]

theorem complexPolynomialTanhEuler_finset_sum {ι : Type*} (S : Finset ι) (k : ℕ)
    (P : ℝ[X]) (f : ι → ℂ → ℂ) {z : ℂ} (hf : ∀ i ∈ S, AnalyticAt ℂ (f i) z)
    (hc : Complex.cosh z ≠ 0) :
    complexPolynomialTanhEuler k P (fun w => ∑ i ∈ S, f i w) z =
      ∑ i ∈ S, complexPolynomialTanhEuler k P (f i) z := by
  simp only [complexPolynomialTanhEuler, complexTanhEulerIteration_finset_sum S _ f hf hc, mul_sum]
  exact sum_comm

theorem complexPolynomialTanhEuler_const_mul_function (k : ℕ) (P : ℝ[X]) (c : ℂ)
    {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hc : Complex.cosh z ≠ 0) :
    complexPolynomialTanhEuler k P (fun w => c * f w) z = c * complexPolynomialTanhEuler k P f z := by
  simp only [complexPolynomialTanhEuler, complexTanhEulerIteration_const_mul _ c hf hc, mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem complex_tanh_euler_power (n : ℕ) {z : ℂ} (hc : Complex.cosh z ≠ 0) :
    (Complex.tanh z * Complex.cosh z ^ 2) * deriv (fun w => Complex.tanh w ^ n) z =
      (n : ℂ) * Complex.tanh z ^ n := by
  have hd := (hasDerivAt_complex_tanh_reciprocal hc).pow n
  change HasDerivAt (fun w => Complex.tanh w ^ n) _ z at hd
  rw [hd.deriv]
  cases n with
  | zero => simp only [Nat.cast_zero, zero_mul, mul_zero]
  | succ n =>
    simp only [Nat.succ_sub_one, pow_succ]
    field_simp

theorem complexTanhEulerIteration_power (j n : ℕ) {z : ℂ} (hc : Complex.cosh z ≠ 0) :
    complexTanhEulerIteration j (fun w => Complex.tanh w ^ n) z =
      (n : ℂ) ^ j * Complex.tanh z ^ n := by
  induction j generalizing z with
  | zero => simp only [complexTanhEulerIteration, pow_zero, one_mul]
  | succ j ih =>
    have he : complexTanhEulerIteration j (fun w => Complex.tanh w ^ n) =ᶠ[𝓝 z]
        (fun w => (n : ℂ) ^ j * Complex.tanh w ^ n) := by
      filter_upwards [Complex.continuous_cosh.continuousAt.eventually_ne hc] with w hw
      exact ih hw
    have hPower : DifferentiableAt ℂ (fun w => Complex.tanh w ^ n) z :=
      ((hasDerivAt_complex_tanh_reciprocal hc).pow n).differentiableAt
    have hd := (hPower.hasDerivAt.const_mul ((n : ℂ) ^ j)).deriv
    rw [complexTanhEulerIteration]
    dsimp only
    rw [he.deriv_eq, hd]
    calc
      _ = (n : ℂ) ^ j * ((Complex.tanh z * Complex.cosh z ^ 2) *
          deriv (fun w => Complex.tanh w ^ n) z) := by ring
      _ = _ := by rw [complex_tanh_euler_power n hc, pow_succ]; ring

theorem complexPolynomialTanhEuler_power {k : ℕ} (P : ℝ[X]) (hP : P.natDegree ≤ k)
    (n : ℕ) {z : ℂ} (hc : Complex.cosh z ≠ 0) :
    complexPolynomialTanhEuler k P (fun w => Complex.tanh w ^ n) z =
      ((P.eval (n : ℝ) : ℝ) : ℂ) * Complex.tanh z ^ n := by
  simp only [complexPolynomialTanhEuler, complexTanhEulerIteration_power _ n hc, ← mul_assoc]
  rw [← sum_mul]
  congr 1
  rw [Polynomial.eval_eq_sum_range' (p := P) (n := k + 1) (by omega)]
  push_cast
  rfl

theorem complexPolynomialTanhEuler_sparse_sum {ι : Type*} [Fintype ι]
    {k : ℕ} (P : ℝ[X]) (hP : P.natDegree ≤ k) (c : ι → ℝ) (n : ι → ℕ)
    (hRoots : ∀ i, P.eval (n i : ℝ) = 0) {z : ℂ} (hc : Complex.cosh z ≠ 0) :
    complexPolynomialTanhEuler k P (fun w => ∑ i, (c i : ℂ) * Complex.tanh w ^ n i) z = 0 := by
  have hAnalytic (i : ι) : AnalyticAt ℂ (fun w => Complex.tanh w ^ n i) z :=
    (Complex.analyticAt_sinh.div Complex.analyticAt_cosh hc).pow (n i)
  have hSum := complexPolynomialTanhEuler_finset_sum univ k P
    (fun i w => (c i : ℂ) * Complex.tanh w ^ n i)
    (fun i _ => analyticAt_const.mul (hAnalytic i)) hc
  dsimp only at hSum
  rw [hSum]
  apply sum_eq_zero
  intro i _
  rw [complexPolynomialTanhEuler_const_mul_function k P (c i : ℂ) (hAnalytic i) hc,
    complexPolynomialTanhEuler_power P hP (n i) hc, hRoots i, Complex.ofReal_zero, zero_mul, mul_zero]

end KacFiniteMomentLimitSet
