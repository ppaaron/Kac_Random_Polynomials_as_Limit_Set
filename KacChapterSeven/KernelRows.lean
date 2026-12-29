import KacChapterSeven.LayerKernel

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

structure LayerRow (m b : Path) (L A σ : ℝ) (w : MarkTable) (n h : ℕ) : Prop where
  params : InwardParameters L m b
  large : 30 ≤ L
  exponent : 0 ≤ A
  degree : 3 ≤ n
  good : w ∉ localFailure L A n m b
  sign : |σ| = 1
  size : 1 ≤ (h:ℝ)
  depth : 16*Real.log (Real.log n) ≤ h
  price : 8*Real.log (8*rowConstant L A) ≤ h

variable {m b : Path} {L A σ : ℝ} {w : MarkTable} {n h q : ℕ} {t : ℝ} {E F : Finset ℕ}

theorem LayerRow.high (hr : LayerRow m b L A σ w n h) (hk : LayerKernel E F t h q)
    {x : ℝ} (hx : t ≤ x) :
    ‖∑ i ∈ Finset.range (n+1), (rowTerm m b σ w i:ℂ) *
      filteredHighDerivativeKernel E F t h q i (x:ℂ)‖ ≤
      Real.exp (-(h:ℝ)/8)*scaleSD m b t⁻¹ := by
  have hd : (highPolynomial E F t h q).natDegree ≤ 2*h := by
    apply (filteredPower_degree _ _ _).trans
    have := hk.card
    omega
  have hu := uniform_damped_row hr.params hr.large hr.exponent hr.degree hk.pos
    (by linarith [hk.small]) hr.good hr.sign le_rfl hr.size
    (show ((highPolynomial E F t h q).natDegree:ℝ) ≤ 2*h by exact_mod_cast hd)
    hr.depth hr.price (a:=0) (x:=x) (fun i _ => hk.high_decay hx i)
  rw [Nat.Ico_zero_eq_range] at hu
  simp_rw [highPolynomial_eval,mul_comm (rowTerm m b σ w _:ℂ),←Complex.ofReal_mul,
    ←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
  exact hu

theorem LayerRow.low (hr : LayerRow m b L A σ w n h) (hk : LayerKernel E F t h q)
    {u : ℕ} (hu : 8*(h:ℝ) ≤ t*u) :
    |∑ i ∈ Finset.Ico u (n+1), filteredNormalizedDerivativeWeight E F t q i *
      rowTerm m b σ w i| ≤ Real.exp (-(h:ℝ)/8)*scaleSD m b t⁻¹ := by
  have hd : (lowPolynomial E F t q).natDegree ≤ 2*h := by
    apply (filteredPower_degree _ _ _).trans
    have := hk.card
    have := hk.room
    omega
  simp_rw [lowPolynomial_eval]
  exact uniform_damped_row hr.params hr.large hr.exponent hr.degree hk.pos
    (by linarith [hk.small]) hr.good hr.sign le_rfl hr.size (by exact_mod_cast hd)
    hr.depth hr.price (fun i hi => hk.low_decay (hu.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.mem_Ico.mp hi).1) hk.pos.le)))

end KacChapterSeven
