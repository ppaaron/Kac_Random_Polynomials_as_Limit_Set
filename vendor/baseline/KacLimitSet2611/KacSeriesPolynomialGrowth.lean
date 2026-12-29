import KacLimitSet2611.KacSeriesDerivativeTail

/-! Rescaling reduces polynomial coefficient growth to the linear case
on every compact subinterval of the unit disk. -/
open Set
open scoped BigOperators

namespace KacLimitSet2611

private theorem summable_succ_pow_mul_geometric (p : ℕ) {r : ℝ} (hr : 0<r) (hr₁ : r<1) :
    Summable (fun j : ℕ => ((j:ℝ)+1)^p*r^j) := by
  have h := (summable_nat_add_iff 1).mpr
    (summable_pow_mul_geometric_of_norm_lt_one p (show ‖r‖<1 by
      rw [Real.norm_eq_abs,abs_of_pos hr]; exact hr₁))
  have he (j : ℕ) : (((j:ℝ)+1)^p*r^(j+1))*r⁻¹ = ((j:ℝ)+1)^p*r^j := by
    rw [pow_succ,mul_assoc,mul_assoc, mul_inv_cancel₀ hr.ne',mul_one]
  simpa only [Nat.cast_add,Nat.cast_one,he] using h.mul_right r⁻¹

theorem hasDerivAt_powerSeries_of_le_polynomial {ξ : ℕ → ℝ} {C x : ℝ} {p : ℕ}
    (hC : 0≤C) (hξ : ∀ j : ℕ, |ξ j|≤C*((j:ℝ)+1)^p) (hx : |x|<1) :
    HasDerivAt (gaussianPowerSeries ξ) (∑' j : ℕ, ξ (j+1)*((j:ℝ)+1)*x^j) x := by
  let a := (|x|+1)/2
  have ha : 0<a := by unfold a; positivity
  have ha₁ : a<1 := by unfold a; linarith
  have hxa : |x|<a := by unfold a; linarith
  let M := ∑' j : ℕ, ((j:ℝ)+1)^p*a^j
  let B := C*M
  let η (j : ℕ) := ξ j*a^j
  have hs := summable_succ_pow_mul_geometric p ha ha₁
  have hM : 0≤M := tsum_nonneg (fun _ => by positivity)
  have hB : 0≤B := mul_nonneg hC hM
  have hη (j : ℕ) : |η j|≤B*((j:ℝ)+1) := by
    unfold η B
    rw [abs_mul,abs_of_nonneg (pow_nonneg ha.le _)]
    calc
      _ ≤ (C*((j:ℝ)+1)^p)*a^j := mul_le_mul_of_nonneg_right (hξ j) (pow_nonneg ha.le _)
      _ = C*(((j:ℝ)+1)^p*a^j) := by ring
      _ ≤ C*M := mul_le_mul_of_nonneg_left (hs.le_tsum _ (fun _ _ => by positivity)) hC
      _ ≤ _ := le_mul_of_one_le_right hB (le_add_of_nonneg_left (Nat.cast_nonneg j))
  have haInv (v : ℝ) : a*(a⁻¹*v)=v := by rw [←mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
  have he : (fun v => gaussianPowerSeries η (a⁻¹*v))=gaussianPowerSeries ξ := by
    funext v
    unfold gaussianPowerSeries
    apply tsum_congr
    intro j
    unfold η
    rw [mul_assoc,←mul_pow,haInv]
  have hw : |a⁻¹*x|<1 := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr ha),mul_comm,←div_eq_mul_inv,div_lt_one ha]
    exact hxa
  have hD := (hasDerivAt_powerSeries_of_le_linear hB hη hw).comp x
    ((hasDerivAt_id x).const_mul a⁻¹)
  simp only [mul_one] at hD
  change HasDerivAt (fun v => gaussianPowerSeries η (a⁻¹*v))
    ((∑' j : ℕ, η (j+1)*((j:ℝ)+1)*(a⁻¹*x)^j)*a⁻¹) x at hD
  rw [he,←tsum_mul_right] at hD
  have hE : (∑' j : ℕ, η (j+1)*((j:ℝ)+1)*(a⁻¹*x)^j*a⁻¹) =
      ∑' j : ℕ, ξ (j+1)*((j:ℝ)+1)*x^j := by
    apply tsum_congr
    intro j
    unfold η
    rw [pow_succ]
    calc
      _ = (ξ (j+1)*((j:ℝ)+1))*((a^j*(a⁻¹*x)^j)*(a*a⁻¹)) := by ring
      _ = _ := by rw [←mul_pow,haInv,mul_inv_cancel₀ ha.ne',mul_one]
  rwa [hE] at hD

theorem exists_powerSeries_poly_coefficient_uniform_bound (p : ℕ) {r : ℝ} (hr : 0<r) (hr₁ : r<1) :
    ∃ M ≥ (0:ℝ), ∀ (ξ : ℕ → ℝ) (C : ℝ), 0≤C →
      (∀ j, |ξ j|≤C*((j:ℝ)+1)^p) → ∀ x : ℝ, |x|≤r →
        |gaussianPowerSeries ξ x|≤C*M := by
  let M := ∑' j : ℕ, ((j:ℝ)+1)^p*r^j
  have hM : 0≤M := tsum_nonneg (fun _ => by positivity)
  refine ⟨M,hM,?_⟩
  intro ξ C hC hξ x hx
  have hs := (summable_succ_pow_mul_geometric p hr hr₁).mul_left C
  have ht (j : ℕ) : ‖ξ j*x^j‖≤C*(((j:ℝ)+1)^p*r^j) := by
    rw [Real.norm_eq_abs,abs_mul,abs_pow,←mul_assoc]
    exact mul_le_mul (hξ j) (pow_le_pow_left₀ (abs_nonneg _) hx _)
      (pow_nonneg (abs_nonneg _) _) (by positivity)
  have h := hs.of_norm_bounded ht
  unfold gaussianPowerSeries
  rw [←Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm h.norm).trans
    ((Summable.tsum_le_tsum ht h.norm hs).trans_eq (by rw [tsum_mul_left]))

end KacLimitSet2611

