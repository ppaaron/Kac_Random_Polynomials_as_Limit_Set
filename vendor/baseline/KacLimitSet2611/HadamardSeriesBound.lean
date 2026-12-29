import KacLimitSet2611.PositiveDeterminantBound

/-! An absolute summable majorant for the Fredholm expansion of a bounded kernel. -/

open Matrix Filter
open scoped BigOperators Topology

namespace KacLimitSet2611

theorem abs_det_le_hadamard_entry_bound (k : ℕ) (A : Matrix (Fin k) (Fin k) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i j, |A i j| ≤ C) :
    |A.det| ≤ (Real.sqrt k*C)^k := by
  apply (abs_det_le_prod_column_norm k A).trans
  have hn (i : Fin k) : ‖(WithLp.toLp 2 (fun j => A j i) : EuclideanSpace ℝ (Fin k))‖ ≤
      Real.sqrt k*C := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hC)).mp
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    have hh (j : Fin k) : (A j i)^2 ≤ C^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hA j i) 2
    calc
      _ ≤ ∑ _ : Fin k, C^2 := Finset.sum_le_sum (fun j _ => hh j)
      _ = _ := by simp
  calc
    _ ≤ ∏ _ : Fin k, Real.sqrt k*C := Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hn i)
    _ = _ := by simp

private noncomputable def hadamardCoefficient (C : ℝ) (k : ℕ) : ℝ :=
  (Real.sqrt k*C)^k/(k.factorial : ℝ)

private theorem hadamardCoefficient_sq (C : ℝ) (k : ℕ) :
    (hadamardCoefficient C k)^2 = ((k:ℝ)*C^2)^k/(k.factorial : ℝ)^2 := by
  rw [hadamardCoefficient, div_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg k)]

private theorem hadamardCoefficient_sq_succ (C : ℝ) {k : ℕ} (hk : 0 < k) :
    (hadamardCoefficient C (k+1))^2 =
      (C^2/((k:ℝ)+1))*(1+1/(k:ℝ))^k*(hadamardCoefficient C k)^2 := by
  have hkr : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hF : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have he : ((k:ℝ)+1)*C^2 = (1+1/(k:ℝ))*((k:ℝ)*C^2) := by
    field_simp [hkr.ne']
  rw [hadamardCoefficient_sq, hadamardCoefficient_sq]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc
    _ = (((k:ℝ)+1)*C^2)^k*C^2/(((k:ℝ)+1)*(k.factorial:ℝ)^2) := by
      rw [pow_succ]
      field_simp [hF, show (k:ℝ)+1 ≠ 0 by positivity]
    _ = _ := by
      rw [he, mul_pow]
      field_simp [hF, show (k:ℝ)+1 ≠ 0 by positivity]

theorem summable_hadamard_entry_bound (C : ℝ) (hC : 0 ≤ C) :
    Summable (fun k : ℕ => (Real.sqrt k*C)^k/(k.factorial : ℝ)) := by
  change Summable (hadamardCoefficient C)
  apply summable_of_ratio_norm_eventually_le (r := (1/2:ℝ)) (by norm_num)
  have ht : Tendsto (fun k : ℕ => (C^2*Real.exp 1)/((k:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, one_mul, mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (C^2*Real.exp 1)
  filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp ht).2 (1/4) (by norm_num)] with k hk hratio
  have hpos : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have ha (n : ℕ) : 0 ≤ hadamardCoefficient C n := by
    unfold hadamardCoefficient
    positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (ha _), abs_of_nonneg (ha _)]
  apply (sq_le_sq₀ (ha _) (mul_nonneg (by norm_num) (ha _))).mp
  have hpow : (1+1/(k:ℝ))^k ≤ Real.exp 1 := by
    have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1+1/(k:ℝ))
      (by simpa only [add_comm] using Real.add_one_le_exp (1/(k:ℝ))) k
    rwa [← Real.exp_nat_mul, mul_one_div_cancel hpos.ne'] at h
  rw [hadamardCoefficient_sq_succ C (by omega), mul_pow]
  calc
    _ ≤ (C^2/((k:ℝ)+1))*Real.exp 1*(hadamardCoefficient C k)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (sq_nonneg _)
    _ ≤ _ := by
      have hh : C^2/((k:ℝ)+1)*Real.exp 1 ≤ (1/2:ℝ)^2 := by
        rw [div_mul_eq_mul_div]
        linarith
      exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)

end KacLimitSet2611
