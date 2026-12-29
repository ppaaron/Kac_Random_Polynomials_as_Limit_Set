import KacChapterSeven.PolynomialGrid

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial

def polyEnvelope (P : ℝ[X]) (L s x : ℝ) := |P.eval x| * Real.exp (-(L*s*x))

theorem polyEnvelope_bound {P : ℝ[X]} {L s x W : ℝ} :
    polyEnvelope P L s x ≤ W ↔ |P.eval x| ≤ W*Real.exp (L*s*x) := by
  rw [polyEnvelope,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]

theorem exponential_grid_cost {r : ℕ} {L x s : ℝ} (hx : 0 ≤ L*x)
    (hc : (s+24)*r ≤ L*x/12) :
    Real.exp (s*r) * ((2*L*x)^r / r.factorial) ≤ Real.exp (L*x/6) := by
  have hn := Real.pow_div_factorial_le_exp (L*x/12) (by positivity) r
  have ht : (24:ℝ)^r ≤ Real.exp (24*r) := by
    rw [mul_comm (24:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 24]) _
  calc
    _ = (Real.exp (s*r) * 24^r) * ((L*x/12)^r / r.factorial) := by
      rw [show 2*L*x=24*(L*x/12) by ring,mul_pow]
      ring
    _ ≤ (Real.exp (s*r) * Real.exp (24*r)) * Real.exp (L*x/12) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity)) hn (by positivity) (by positivity)
    _ ≤ _ := by rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]; linarith only [hc]

/-- C.20 via interpolation at translated lattice nodes. -/
theorem weighted_decay {r : ℕ} {P : ℝ[X]} (hp : P.natDegree ≤ r)
    {L x s W : ℝ} (hL : 0 < L) (hs : 1/3 ≤ s) (hw : 0 ≤ W)
    (hv : ∀ t ∈ Icc (0:ℝ) (r/L), polyEnvelope P L s t ≤ W)
    (hc : (s+24)*r ≤ L*x/12) :
    polyEnvelope P L s x ≤ W*Real.exp (-(L*x/6)) := by
  have hs' : 0 < s := by linarith
  have hx : (r:ℝ) ≤ L*x := by nlinarith [mul_nonneg hs'.le (Nat.cast_nonneg (α:=ℝ) r)]
  have hd := polynomial_grid_bound hp hL hx (show 0 ≤ W*Real.exp (s*r) by positivity)
    (fun t ht => (polyEnvelope_bound.mp (hv t ht)).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by
        linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ hL).mp ht.2) hs'.le])) hw))
  rw [mul_assoc] at hd
  have hx' := (Nat.cast_nonneg r).trans hx
  have hh := hd.trans (mul_le_mul_of_nonneg_left (exponential_grid_cost hx' hc) hw)
  apply polyEnvelope_bound.mpr
  rw [mul_assoc,←Real.exp_add]
  exact hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_right hs hx'])) hw)

end KacChapterSeven
