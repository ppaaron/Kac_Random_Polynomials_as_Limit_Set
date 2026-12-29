import KacChapterSeven.CoreJets

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem grid_loss {T B : ℝ} (ht : 1 ≤ T) (hb : 0 < B) (i : ℕ) :
    gaussianCoefficientMeasure.real (gaussianGridJetCellBad i (jetMesh T B) (jetScale T)) ≤
      16*(B+3)*gaussianBadCellCovarianceFactor/T^4 := by
  have hp := zero_lt_one.trans_le ht
  have hm : (jetMesh T B:ℝ)+2 ≤ (B+3)*T^6 := by
    unfold jetMesh
    linarith only [one_le_pow₀ ht (n:=6),Nat.ceil_lt_add_one (by positivity : 0 ≤ B*T^6)]
  have hd := zero_le_one.trans one_le_gaussianBadCellCovarianceFactor
  have hu := gaussianGridJetCellBad_measureReal_le (i:ℝ) (jetMesh T B)
    (show 0 ≤ jetScale T by unfold jetScale; positivity)
  apply hu.trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm
    (sq_nonneg (4*jetScale T))) hd).trans_eq
  unfold jetScale
  field_simp
  ring

theorem jet_exception_small {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ T in atTop, ∀ a b : ℝ, 0 ≤ a → b ≤ T →
      ∃ F : Set Path, gaussianCoefficientMeasure.real F ≤ δ ∧ ∀ g ∉ F, JetSafe T a b g := by
  obtain ⟨C,hC,B,hB,hder⟩ := exists_gaussianUnitDerivativeBad_measureReal_le
  let D := gaussianBadCellCovarianceFactor
  have hD : 0 ≤ D := zero_le_one.trans one_le_gaussianBadCellCovarianceFactor
  have ht₁ := (tendsto_pow_atTop (by decide : 5 ≠ 0) (α:=ℝ)).const_div_atTop (4*D)
  have ht₂ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (2*C)
  have ht₃ := (tendsto_pow_atTop (by decide : 3 ≠ 0) (α:=ℝ)).const_div_atTop (32*(B+3)*D)
  have hu := (ht₁.add ht₂).add ht₃
  simp only [pow_one,mul_zero,zero_add] at hu
  filter_upwards [hu.eventually (ge_mem_nhds hd),eventually_ge_atTop 1] with T hh ht a b ha hb
  have hp := zero_lt_one.trans_le ht
  refine ⟨jetException T B a b,?_,fun _ hg => jet_safe hp hB ha hb hg⟩
  let A := C*Real.exp (-T)+16*(B+3)*D/T^4
  have hA : 0 ≤ A := by unfold A; positivity
  apply (measureReal_union_le _ _).trans
  apply (add_le_add (gaussianEndpointCellBad_measureReal_le a b
    (show 0 ≤ jetScale T by unfold jetScale; positivity)) (measureReal_biUnion_finset_le _ _)).trans
  have hstep (i : ℕ) : gaussianCoefficientMeasure.real (gaussianUnitDerivativeBad i (B*T) ∪
      gaussianGridJetCellBad i (jetMesh T B) (jetScale T)) ≤ A :=
    (measureReal_union_le _ _).trans (add_le_add (hder T ht _) (grid_loss ht hB _))
  apply (add_le_add le_rfl (Finset.sum_le_sum (fun i _ => hstep i))).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right (show (⌊T⌋₊:ℝ)+1 ≤ 2*T by
    linarith only [ht,Nat.floor_le hp.le]) hA)).trans
  apply le_trans _ hh
  change 4*jetScale T*D+2*T*A ≤ _
  unfold jetScale A
  apply le_of_eq
  field_simp
  ring

end KacChapterSeven
