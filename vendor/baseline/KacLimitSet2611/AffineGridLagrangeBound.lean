import KacLimitSet2611.AffineGridLagrangeDenominator
import KacLimitSet2611.LagrangeNumeratorCoeff

/-! A polynomial of degree less than the number of affine grid sites has
each coefficient bounded by its sampled values, with the exact binomial factor. -/
open Finset Polynomial
open scoped BigOperators

namespace KacLimitSet2611

private theorem abs_affine_lagrange_basis_coeff_le {d : ℕ}
    (a step : ℝ) (hstep : 0 < step) {R : ℝ}
    (hz : ∀ j : Fin d, |a+step*(j.val:ℝ)| ≤ R) (i : Fin d) {l : ℕ} (hl : l ≤ d-1) :
    |(Lagrange.basis univ (fun j : Fin d => a+step*(j.val:ℝ)) i).coeff l| ≤
      ((d-1).choose l:ℝ)*R^(d-1-l) /
        (step^(d-1)*(i.val.factorial:ℝ)*((d-1-i.val).factorial:ℝ)) := by
  let z (j : Fin d) := a+step*(j.val:ℝ)
  let S := (univ : Finset (Fin d)).erase i
  have hS : S.card=d-1 := by simp [S]
  let P : ℝ[X] := ∏ j ∈ S, ((X:ℝ[X])-C (z j))
  let q := ∏ j ∈ S, (z i-z j)⁻¹
  have he : Lagrange.basis univ z i=C q*P := by
    unfold Lagrange.basis
    change (∏ j ∈ S, Lagrange.basisDivisor (z i) (z j))=C q*P
    simp only [Lagrange.basisDivisor,prod_mul_distrib,←map_prod C,q,P]
  have hq : |q|=(step^(d-1)*(i.val.factorial:ℝ)*((d-1-i.val).factorial:ℝ))⁻¹ := by
    unfold q
    rw [Finset.abs_prod]
    simp only [abs_inv,prod_inv_distrib]
    rw [prod_affineGrid_erase_abs_sub_eq a step hstep.le i]
  have hn : |P.coeff l| ≤ ((d-1).choose l:ℝ)*R^(d-1-l) := by
    have h := abs_coeff_prod_X_sub_C_le S z (fun j _ => hz j) (by simpa only [hS] using hl)
    simpa only [hS] using h
  change |(Lagrange.basis univ z i).coeff l| ≤ _
  rw [he,Polynomial.coeff_C_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_left hn (abs_nonneg _)).trans_eq ?_
  rw [hq,div_eq_mul_inv,mul_comm]

theorem abs_coeff_le_of_affineGrid_samples {d : ℕ} {a step R M : ℝ} (hstep : 0 < step)
    (hz : ∀ j : Fin d, |a+step*(j.val:ℝ)| ≤ R) (hM : 0 ≤ M)
    {p : ℝ[X]} (hp : p.degree < d)
    (hval : ∀ j : Fin d, |p.eval (a+step*(j.val:ℝ))| ≤ M) {l : ℕ} (hl : l < d) :
    |p.coeff l| ≤
      M*(2:ℝ)^(d-1)*((d-1).choose l:ℝ)*R^(d-1-l) /
        (step^(d-1)*((d-1).factorial:ℝ)) := by
  let z (j : Fin d) := a+step*(j.val:ℝ)
  let A := ((d-1).choose l:ℝ)*R^(d-1-l)
  let B := step^(d-1)*((d-1).factorial:ℝ)
  have hB : 0 < B := by unfold B; positivity
  have hz' : Function.Injective z := by
    intro i j h
    apply Fin.ext
    have hh : (i.val:ℝ)=(j.val:ℝ) := by
      change a+step*(i.val:ℝ)=a+step*(j.val:ℝ) at h
      exact mul_left_cancel₀ hstep.ne' (add_left_cancel h)
    exact Nat.cast_injective hh
  have he : p.coeff l = ∑ j : Fin d, p.eval (z j)*(Lagrange.basis univ z j).coeff l := by
    have hd : p.degree < ((univ : Finset (Fin d)).card:WithBot ℕ) := by simpa only [card_univ,Fintype.card_fin] using hp
    nth_rw 1 [Lagrange.eq_interpolate hz'.injOn hd]
    simp only [Lagrange.interpolate_apply,Polynomial.finset_sum_coeff,Polynomial.coeff_C_mul]
  have hb (i : Fin d) : |(Lagrange.basis univ z i).coeff l| ≤
      (A/B)*((d-1).choose i.val:ℝ) := by
    have h := abs_affine_lagrange_basis_coeff_le a step hstep hz i (by omega : l ≤ d-1)
    refine h.trans_eq ?_
    have he : (((d-1).choose i.val:ℕ):ℝ)*(i.val.factorial:ℝ)*((d-1-i.val).factorial:ℝ)
        = ((d-1).factorial:ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show i.val≤d-1 by have := i.isLt; omega)
    change A/(step^(d-1)*(i.val.factorial:ℝ)*((d-1-i.val).factorial:ℝ)) =
      A/B*((d-1).choose i.val:ℝ)
    unfold B
    field_simp [hstep.ne']
    linear_combination -A * he
  have hsum : (∑ i : Fin d, ((d-1).choose i.val:ℝ))=(2:ℝ)^(d-1) := by
    have hd : d-1+1=d := by omega
    have h := Nat.sum_range_choose (d-1)
    rw [hd] at h
    have hs : (∑ i : Fin d, (d-1).choose i.val)=2^(d-1) := by
      calc
        _ = ∑ i ∈ Finset.range d, (d-1).choose i :=
          Fin.sum_univ_eq_sum_range (fun i : ℕ => (d-1).choose i) d
        _ = _ := h
    exact_mod_cast hs
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin d, M*((A/B)*((d-1).choose i.val:ℝ)) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hval i) (hb i) (abs_nonneg _) hM
    _ = (2:ℝ)^(d-1)*(M*(A/B)) := by
      simp only [←mul_assoc,←Finset.mul_sum,hsum]
      ring
    _ = _ := by unfold A B; ring

end KacLimitSet2611
