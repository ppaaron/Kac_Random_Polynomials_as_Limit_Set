import KacLimitSet2611.GaussianMatrixSignPfaffian
import KacLimitSet2611.PairedPfaffianFinset

/-! For every subset of ordered intervals, the Pfaffian of the corresponding
endpoint matrix integrates the product of the endpoint signs. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace KacLimitSet2611

def pairBefore {ι : Type*} [LinearOrder ι] (x y : ι × Fin 2) : Prop :=
  x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2

instance {ι : Type*} [LinearOrder ι] (x y : ι × Fin 2) : Decidable (pairBefore x y) := by
  unfold pairBefore
  infer_instance

theorem pairBefore_asymm {ι : Type*} [LinearOrder ι] {x y : ι × Fin 2}
    (h : pairBefore x y) : ¬ pairBefore y x := by
  intro h'
  rcases h with h | ⟨he,h⟩ <;> rcases h' with h' | ⟨he',h'⟩
  · exact h.asymm h'
  · exact h.ne he'.symm
  · exact h'.ne he.symm
  · exact h.asymm h'

def gaussianPairValue {ι : Type*} (l r : ι → ℝ) (p : ι × Fin 2) : ℝ :=
  if p.2 = 0 then l p.1 else r p.1

noncomputable def gaussianPairSignMatrix {ι : Type*} [LinearOrder ι] (l r : ι → ℝ) :
    Matrix (ι × Fin 2) (ι × Fin 2) ℝ :=
  Matrix.of fun x y =>
    (if pairBefore x y then gaussianOrderedSignKernel (gaussianPairValue l r x) (gaussianPairValue l r y) else 0) -
    (if pairBefore y x then gaussianOrderedSignKernel (gaussianPairValue l r y) (gaussianPairValue l r x) else 0)

theorem gaussianPairSignMatrix_skew {ι : Type*} [LinearOrder ι] (l r : ι → ℝ) :
    (gaussianPairSignMatrix l r).transpose = -(gaussianPairSignMatrix l r) := by
  ext i j
  simp only [gaussianPairSignMatrix, Matrix.of_apply, Matrix.transpose_apply, Matrix.neg_apply, neg_sub]

private theorem pairValue_le_of_pairBefore {ι : Type*} [LinearOrder ι] {l r : ι → ℝ}
    (h : ∀ i, l i ≤ r i) (hsep : ∀ i j, i < j → r i ≤ l j) {a b : ι × Fin 2}
    (hab : pairBefore a b) : gaussianPairValue l r a ≤ gaussianPairValue l r b := by
  rcases a with ⟨i,s⟩
  rcases b with ⟨j,t⟩
  rcases hab with hlt | ⟨heq,hst⟩
  · have hi : gaussianPairValue l r (i,s) ≤ r i := by
      simp only [gaussianPairValue]
      split
      · exact h i
      · exact le_rfl
    have hj : l j ≤ gaussianPairValue l r (j,t) := by
      simp only [gaussianPairValue]
      split
      · exact le_rfl
      · exact h j
    exact hi.trans ((hsep i j hlt).trans hj)
  · change i = j at heq
    subst j
    fin_cases s <;> fin_cases t
    all_goals try norm_num [Fin.lt_def] at hst
    simpa [gaussianPairValue] using h i

private theorem pairEnumeration_before_of_lt {ι : Type*} [LinearOrder ι] (S : Finset ι)
    {i j : Fin (2*S.card)} (h : i < j) :
    pairBefore
      ((pfaffianPairEnumeration (S.orderIsoOfFin rfl).toEquiv i).1.val,
        (pfaffianPairEnumeration (S.orderIsoOfFin rfl).toEquiv i).2)
      ((pfaffianPairEnumeration (S.orderIsoOfFin rfl).toEquiv j).1.val,
        (pfaffianPairEnumeration (S.orderIsoOfFin rfl).toEquiv j).2) := by
  obtain ⟨⟨a,s⟩,rfl⟩ := (pfaffianPairEquiv S.card).surjective i
  obtain ⟨⟨b,t⟩,rfl⟩ := (pfaffianPairEquiv S.card).surjective j
  simp only [pfaffianPairEnumeration_of_pair, pairBefore]
  have hn := Fin.lt_def.mp h
  rw [pfaffianPairEquiv_val, pfaffianPairEquiv_val] at hn
  have hs := s.isLt
  have ht := t.isLt
  by_cases hab : a < b
  · exact Or.inl ((S.orderIsoOfFin rfl).strictMono hab)
  · have he : a = b := Fin.eq_of_val_eq (by
      have hb : b.val ≤ a.val := Fin.le_def.mp (le_of_not_gt hab)
      omega)
    subst b
    exact Or.inr ⟨rfl, Fin.lt_def.mpr (by omega)⟩

theorem pairedMatrixPfaffianOn_gaussianPairSign {ι : Type*} [LinearOrder ι] (S : Finset ι)
    (l r : ι → ℝ) (h : ∀ i, l i ≤ r i) (hsep : ∀ i j, i < j → r i ≤ l j) :
    pairedMatrixPfaffianOn S (gaussianPairSignMatrix l r) =
      ∫ ω, ∏ i ∈ S, (Real.sign (gaussianRegularProcess (l i) ω) *
        Real.sign (gaussianRegularProcess (r i) ω)) ∂gaussianCoefficientMeasure := by
  let e := pfaffianPairEnumeration (S.orderIsoOfFin rfl).toEquiv
  let q (i : Fin (2*S.card)) : ι × Fin 2 := ((e i).1.val,(e i).2)
  let v (i : Fin (2*S.card)) := gaussianPairValue l r (q i)
  have hb {i j : Fin (2*S.card)} (hij : i < j) : pairBefore (q i) (q j) :=
    pairEnumeration_before_of_lt S hij
  have hm : Monotone v := monotone_iff_forall_lt.mpr (fun _ _ hij =>
    pairValue_le_of_pairBefore h hsep (hb hij))
  have hmat : (gaussianPairSignMatrix l r).submatrix q q = gaussianIndexedSignMatrix v := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [gaussianPairSignMatrix, gaussianIndexedSignMatrix, hij, hb hij, pairBefore_asymm (hb hij), v]
    · simp [gaussianPairSignMatrix, gaussianIndexedSignMatrix]
    · simp [gaussianPairSignMatrix, gaussianIndexedSignMatrix, hji, hji.asymm, hb hji,
        pairBefore_asymm (hb hji), v]
  change matrixPfaffian ((gaussianPairSignMatrix l r).submatrix q q) = _
  rw [hmat, ← gaussianSignMoment_eq_matrixPfaffian_of_monotone v hm]
  unfold shiftedGaussianSignMoment shiftedGaussianSignProduct
  apply integral_congr_ae
  filter_upwards with ω
  let f (x : S × Fin 2) := Real.sign (gaussianRegularProcess (gaussianPairValue l r (x.1.val,x.2)) ω)
  simp only [Pi.zero_apply, add_zero]
  change (∏ i : Fin (2*S.card), f (e i)) = _
  rw [e.prod_comp, Fintype.prod_prod_type]
  have he (i : S) : (∏ j : Fin 2, f (i,j)) =
      Real.sign (gaussianRegularProcess (l i.val) ω) *
        Real.sign (gaussianRegularProcess (r i.val) ω) := by
    simp [f, gaussianPairValue, Fin.prod_univ_two]
  simp_rw [he]
  exact Finset.prod_coe_sort S (fun i : ι =>
    Real.sign (gaussianRegularProcess (l i) ω) * Real.sign (gaussianRegularProcess (r i) ω))

end KacLimitSet2611
