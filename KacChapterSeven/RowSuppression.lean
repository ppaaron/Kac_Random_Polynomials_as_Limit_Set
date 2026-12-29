import KacChapterSeven.RowPrice

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 Polynomial

theorem row_suppression {n d : ℕ} {A H L : ℝ} (hn : 3 ≤ n) (hA : 0 ≤ A)
    (hH : 1 ≤ H) (hd : (d:ℝ) ≤ 2*H) (hh : 16*Real.log (Real.log n) ≤ H)
    (hC : 8*Real.log (8*rowConstant L A) ≤ H) :
    rowDepth n * rowPrice L A H n d ≤ Real.exp (-H/8) := by
  have ht : 0 < Real.log n := zero_lt_one.trans_le (row_depth hn).1
  have hc := rowConstant_pos L hA
  have h₁ : rowConstant L A ≤ Real.exp (H/8)/8 := by
    have h' : 8*rowConstant L A ≤ Real.exp (H/8) :=
      (Real.log_le_iff_le_exp (by positivity)).mp (by linarith)
    linarith
  have h₂ : H ≤ 8*Real.exp (H/8) := by linarith only [Real.add_one_le_exp (H/8)]
  have h₃ : Real.log n ≤ Real.exp (H/16) :=
    (Real.log_le_iff_le_exp ht).mp (by linarith)
  apply (row_price_bound hn hA hH hd L).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul h₁ h₂ (by linarith) (by positivity))
    (pow_le_pow_left₀ ht.le h₃ 2) (sq_nonneg _) (by positivity)) (Real.exp_pos (-H/2)).le).trans
  rw [show Real.exp (H/8)/8*(8*Real.exp (H/8))=Real.exp (H/8)*Real.exp (H/8) by ring,
    sq,←Real.exp_add,←Real.exp_add,←Real.exp_add,←Real.exp_add]
  exact le_of_eq (by congr 1; ring)

theorem uniform_damped_row {m b : Path} {L A σ H t x : ℝ} {w : MarkTable} {n a u : ℕ}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hA : 0 ≤ A) (hn : 3 ≤ n)
    (ht : 0 < t) (ht' : t ≤ 1) (hw : w ∉ localFailure L A n m b) (hσ : |σ| = 1)
    (hu : u ≤ n+1) {P : ℝ[X]} (hH : 1 ≤ H) (hd : (P.natDegree:ℝ) ≤ 2*H)
    (hh : 16*Real.log (Real.log n) ≤ H) (hC : 8*Real.log (8*rowConstant L A) ≤ H)
    (hf : ∀ i ∈ Finset.Ico a u,
      √((i:ℝ)+1) * |dampedPolynomial P x i| ≤ 4*Real.exp (-H/2-t*i/16)) :
    |∑ i ∈ Finset.Ico a u, dampedPolynomial P x i * rowTerm m b σ w i| ≤
      Real.exp (-H/8) * scaleSD m b t⁻¹ := by
  have hs := scaleSD_pos (all_scales hp (by linarith)) b t⁻¹
  apply le_trans _ (mul_le_mul_of_nonneg_right (row_suppression hn hA hH hd hh hC) hs.le)
  rw [mul_assoc]
  have hr : 0 ≤ rowPrice L A H n P.natDegree := by
    have := rowFactor_pos hn L hA
    unfold rowPrice rowDecay
    positivity
  refine dyadic_rows (mul_nonneg hr hs.le) (hu.trans_lt (row_depth hn).2.1) ?_
  intro J i j hi hj hi' hj'
  exact damped_row_block hp hL hA hn ht ht' hw hσ hi' hj' (hj.trans hu)
    (fun l hl => hf _ (Finset.Ico_subset_Ico hi hj hl))

end KacChapterSeven
