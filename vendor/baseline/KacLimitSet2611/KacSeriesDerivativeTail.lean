import KacLimitSet2611.KacAbelDerivative
import Mathlib.Analysis.SpecificLimits.Normed

/-! Differentiate the power series under a linear coefficient envelope.
The resulting derivative tail has a geometric bound with an explicit radius margin. -/
open Finset Filter Set
open scoped Topology BigOperators

namespace KacLimitSet2611

private theorem hasSum_linear_geometric {r : ℝ} (hr : 0≤r) (hr₁ : r<1) :
    HasSum (fun j : ℕ => ((j:ℝ)+1)*r^j) (1/(1-r)^2) := by
  simpa only [Nat.choose_one_right,Nat.cast_add,Nat.cast_one] using
    hasSum_choose_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_eq_abs,abs_of_nonneg hr])

private theorem hasSum_quadratic_geometric {r : ℝ} (hr : 0≤r) (hr₁ : r<1) :
    HasSum (fun j : ℕ => ((j:ℝ)+1)*((j:ℝ)+2)*r^j) (2/(1-r)^3) := by
  have hs := (hasSum_choose_mul_geometric_of_norm_lt_one 2
    (show ‖r‖<1 by rwa [Real.norm_eq_abs,abs_of_nonneg hr])).mul_left (2:ℝ)
  convert hs using 1
  · funext j
    have he : ((j:ℝ)+2)*((j:ℝ)+1) = ((j+2).choose 2:ℝ)*2 := by
      have h := Nat.add_one_mul_choose_eq (j+1) 1
      simp only [Nat.choose_one_right] at h
      exact_mod_cast h
    linarith only [congrArg (fun t : ℝ => t*r^j) he]
  · ring

private theorem summable_powerSeriesDerivative_of_le_linear {ξ : ℕ → ℝ} {C r x : ℝ}
    (hC : 0≤C) (hr : 0≤r) (hr₁ : r<1) (hx : |x|≤r)
    (hξ : ∀ j : ℕ, |ξ j|≤C*((j:ℝ)+1)) :
    Summable (fun j : ℕ => ξ (j+1)*((j:ℝ)+1)*x^j) := by
  apply ((hasSum_quadratic_geometric hr hr₁).summable.mul_left C).of_norm_bounded
  intro j
  have hcast : 0≤(j:ℝ)+1 := by positivity
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hcast,abs_pow]
  have he : C*(((j:ℝ)+1)*((j:ℝ)+2)*r^j) = (C*((j:ℝ)+2)*((j:ℝ)+1))*r^j := by ring
  rw [he]
  apply mul_le_mul
  · apply mul_le_mul_of_nonneg_right _ hcast
    simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using hξ (j+1)
  · exact pow_le_pow_left₀ (abs_nonneg _) hx _
  · positivity
  · positivity

theorem hasDerivAt_powerSeries_of_le_linear {ξ : ℕ → ℝ} {C x : ℝ}
    (hC : 0≤C) (hξ : ∀ j : ℕ, |ξ j|≤C*((j:ℝ)+1)) (hx : |x|<1) :
    HasDerivAt (gaussianPowerSeries ξ) (∑' j : ℕ, ξ (j+1)*((j:ℝ)+1)*x^j) x := by
  let r := (|x|+1)/2
  have hr : 0≤r := by unfold r; positivity
  have hr₁ : r<1 := by unfold r; linarith
  have hxr : |x| < r := by unfold r; linarith
  let u (j : ℕ) := C * ((j:ℝ)*((j:ℝ)+1)*r^(j-1))
  have hu : Summable u := by
    apply (summable_nat_add_iff 1).mp
    simpa only [u,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,add_assoc,one_add_one_eq_two] using
      (hasSum_quadratic_geometric hr hr₁).summable.mul_left C
  let f (j : ℕ) (t : ℝ) := ξ j*t^j
  let g (j : ℕ) (t : ℝ) := ξ j*(j:ℝ)*t^(j-1)
  have hm : x ∈ Metric.ball (0:ℝ) r := by
    simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using hxr
  have hsum : Summable (fun j => f j x) := by
    apply ((hasSum_linear_geometric hr hr₁).summable.mul_left C).of_norm_bounded
    intro j
    simp only [f,Real.norm_eq_abs,abs_mul,abs_pow,←mul_assoc]
    exact mul_le_mul (hξ j) (pow_le_pow_left₀ (abs_nonneg _) hxr.le _)
      (pow_nonneg (abs_nonneg _) _) (by positivity)
  have hD : HasDerivAt (gaussianPowerSeries ξ) (∑' j, g j x) x := by
    refine hasDerivAt_tsum_of_isPreconnected (y₀ := x) hu Metric.isOpen_ball
      (convex_ball (0:ℝ) r).isPreconnected (g := f) (g' := g) ?_ ?_ hm hsum hm
    · intro j t _
      simpa only [f,g,mul_assoc] using (hasDerivAt_pow j t).const_mul (ξ j)
    · intro j t ht
      have ht' : |t| ≤ r :=
        (by simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using ht : |t|<r).le
      have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
      simp only [g,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hj]
      calc
        _ ≤ (C*((j:ℝ)+1)*(j:ℝ))*r^(j-1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hξ j) hj)
            (pow_le_pow_left₀ (abs_nonneg _) ht' _) (pow_nonneg (abs_nonneg _) _) (by positivity)
        _ = _ := by unfold u; ring
  have hs := summable_powerSeriesDerivative_of_le_linear hC hr hr₁ hxr.le hξ
  have hsb : Summable (fun j => g j x) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [g,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] using hs
  have he := hsb.sum_add_tsum_nat_add 1
  simp only [g,Finset.sum_range_one,Nat.cast_zero,mul_zero,zero_mul,zero_add,
    Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] at he
  rwa [←he] at hD

theorem abs_deriv_powerSeries_sub_kacEval_le {ξ : ℕ → ℝ} (n : ℕ) {C r x : ℝ}
    (hC : 0≤C) (hr : 0≤r) (hr₁ : r<1) (hx : |x|≤r)
    (hξ : ∀ j : ℕ, |ξ j| ≤ C*((j:ℝ)+1)) :
    |deriv (gaussianPowerSeries ξ) x - deriv (kacEval ξ n) x| ≤
      C*((n:ℝ)+2)^2*r^n*(2/(1-r)^3) := by
  let H (j : ℕ) := ξ (j+1)*((j:ℝ)+1)*x^j
  let A := C*((n:ℝ)+2)^2*r^n
  have hs : Summable H := summable_powerSeriesDerivative_of_le_linear hC hr hr₁ hx hξ
  have he : deriv (kacEval ξ n) x = ∑ j ∈ Finset.range n, H j := by
    rw [(hasDerivAt_kacEval ξ n x).deriv,Finset.sum_range_succ']
    simp only [H,Nat.cast_zero,zero_mul,mul_zero,add_zero,
      Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  rw [(hasDerivAt_powerSeries_of_le_linear hC hξ (hx.trans_lt hr₁)).deriv,he]
  change |(∑' j, H j) - ∑ j ∈ Finset.range n, H j| ≤ A*(2/(1-r)^3)
  rw [←hs.sum_add_tsum_nat_add n,add_sub_cancel_left]
  have hsum := (hasSum_quadratic_geometric hr hr₁).mul_left A
  have hterm (j : ℕ) : ‖H (j+n)‖ ≤ A*(((j:ℝ)+1)*((j:ℝ)+2)*r^j) := by
    have h₁ : (j:ℝ)+n+1 ≤ ((n:ℝ)+2)*((j:ℝ)+1) := by
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) j),
        Nat.cast_nonneg (α := ℝ) j]
    have h₂ : (j:ℝ)+n+2 ≤ ((n:ℝ)+2)*((j:ℝ)+2) := by
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) j),
        Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) j]
    have h₃ : |ξ (j+n+1)| ≤ C*((j:ℝ)+n+2) := by
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using hξ (j+n+1)
    simp only [H,Nat.cast_add,Real.norm_eq_abs,abs_mul,abs_pow,
      abs_of_nonneg (by positivity : 0≤(j:ℝ)+n+1)]
    calc
      _ ≤ (C*((j:ℝ)+n+2)*((j:ℝ)+n+1))*r^(j+n) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right h₃ (by positivity))
          (pow_le_pow_left₀ (abs_nonneg _) hx _) (pow_nonneg (abs_nonneg _) _) (by positivity)
      _ ≤ (C*(((n:ℝ)+2)*((j:ℝ)+2))*(((n:ℝ)+2)*((j:ℝ)+1)))*r^(j+n) := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left h₂ hC) h₁ (by positivity) (by positivity)
      _ = _ := by unfold A; rw [pow_add]; ring
  rw [←Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm ((hsum.summable).of_norm_bounded hterm).norm).trans
    ((Summable.tsum_le_tsum hterm ((hsum.summable).of_norm_bounded hterm).norm hsum.summable).trans_eq
      hsum.tsum_eq)

end KacLimitSet2611

