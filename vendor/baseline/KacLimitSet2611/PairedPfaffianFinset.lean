import KacLimitSet2611.OnePairedPfaffianUpdate

/-! Pfaffians on subsets of consecutive pairs and the expansion in pair weights. -/

open Matrix
open scoped BigOperators

namespace KacLimitSet2611

variable {ι : Type*} [LinearOrder ι]

private def liftPair (S : Finset ι) (x : S × Fin 2) : ι × Fin 2 := (x.1.val,x.2)

noncomputable def pairedMatrixPfaffianOn (S : Finset ι)
    (A : Matrix (ι × Fin 2) (ι × Fin 2) ℝ) : ℝ :=
  pairedMatrixPfaffianWith (S.orderIsoOfFin rfl).toEquiv
    (A.submatrix (liftPair S) (liftPair S))

private noncomputable def pairEnumerationErase (S : Finset ι) (a : ι) (ha : a ∈ S) :
    Fin ((S.erase a).card+1) ≃ S := by
  let g := ((S.erase a).orderIsoOfFin rfl).toEquiv
  let f : Fin ((S.erase a).card+1) → S :=
    Fin.cases ⟨a,ha⟩ (fun j => ⟨(g j).val, Finset.mem_of_mem_erase (g j).property⟩)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j
    refine Fin.cases ?_ (fun m => ?_) i
    · refine Fin.cases (fun _ => rfl) (fun n h => ?_) j
      exact ((Finset.mem_erase.mp (g n).property).1 (congrArg Subtype.val h).symm).elim
    · refine Fin.cases (fun h => ?_) (fun n h => ?_) j
      · exact ((Finset.mem_erase.mp (g m).property).1 (congrArg Subtype.val h)).elim
      · have hv : (g m).val = (g n).val := congrArg (fun x : S => x.val) h
        exact congrArg Fin.succ (g.injective (Subtype.ext hv))
  · intro i
    by_cases hi : i.val = a
    · exact ⟨0,Subtype.ext hi.symm⟩
    · let j : S.erase a := ⟨i.val,Finset.mem_erase.mpr ⟨hi,i.property⟩⟩
      have hv : (g (g.symm j)).val = j.val :=
        congrArg (fun x : S.erase a => x.val) (g.apply_symm_apply j)
      exact ⟨(g.symm j).succ, Subtype.ext hv⟩

private theorem pairedMatrixPfaffianOn_eq_with {S : Finset ι} {k : ℕ}
    (hk : S.card = k) (e : Fin k ≃ S) (A : Matrix (ι × Fin 2) (ι × Fin 2) ℝ)
    (hA : A.transpose = -A) :
    pairedMatrixPfaffianOn S A = pairedMatrixPfaffianWith e (A.submatrix (liftPair S) (liftPair S)) := by
  subst k
  exact pairedMatrixPfaffianWith_change _ e _ (matrix_submatrix_skew hA _)

private theorem pairedMatrixPfaffianOn_add_pair (S : Finset ι) (a : ι) (ha : a ∈ S)
    (A : Matrix (ι × Fin 2) (ι × Fin 2) ℝ) (hA : A.transpose = -A) (c : ℝ) :
    pairedMatrixPfaffianOn S (A+c • pairedSkewEdge a) =
      pairedMatrixPfaffianOn S A + c * pairedMatrixPfaffianOn (S.erase a) A := by
  let e := pairEnumerationErase S a ha
  let B := A.submatrix (liftPair S) (liftPair S)
  have hb : B.transpose = -B := matrix_submatrix_skew hA _
  have hk : S.card = (S.erase a).card+1 := by
    rw [Finset.card_erase_of_mem ha]
    have : 0 < S.card := Finset.card_pos.mpr ⟨a,ha⟩
    omega
  have hc : (A+c • pairedSkewEdge a).transpose = -(A+c • pairedSkewEdge a) := by
    rw [transpose_add, transpose_smul, hA, pairedSkewEdge_skew, smul_neg, ← neg_add]
  have hC : (A+c • pairedSkewEdge a).submatrix (liftPair S) (liftPair S) =
      B+c • pairedSkewEdge (e 0) := by
    ext x y
    have hx (z : S × Fin 2) (t : Fin 2) : liftPair S z = (a,t) ↔ z = (e 0,t) := by
      constructor
      · intro he
        have ht : z.2 = t := congrArg (fun y : ι × Fin 2 => y.2) he
        exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) ht
      · rintro rfl
        rfl
    simp only [submatrix_apply, add_apply, smul_apply, B, pairedSkewEdge, of_apply, hx]
  rw [pairedMatrixPfaffianOn_eq_with hk e _ hc, hC, pairedMatrixPfaffianOn_eq_with hk e _ hA,
    pairedMatrixPfaffianWith_add_first_pair e B hb]
  congr 2

private theorem sum_powerset_of_insert {T : Finset ι} {a : ι} (ha : a ∉ T)
    (F : Finset ι → ℝ) :
    (∑ U ∈ (insert a T).powerset, F U) =
      (∑ U ∈ T.powerset, F U) + ∑ U ∈ T.powerset, F (insert a U) := by
  rw [Finset.powerset_insert]
  have hd : Disjoint T.powerset (T.powerset.image (insert a)) := by
    refine Finset.disjoint_left.mpr (fun U hU hV => ?_)
    obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hV
    exact ha (Finset.mem_powerset.mp hU (Finset.mem_insert_self _ _))
  rw [Finset.sum_union hd, Finset.sum_image]
  intro U hU V hV h
  have hu : a ∉ U := fun hn => ha (Finset.mem_powerset.mp hU hn)
  have hv : a ∉ V := fun hn => ha (Finset.mem_powerset.mp hV hn)
  simpa only [Finset.erase_insert hu, Finset.erase_insert hv] using congrArg (·.erase a) h

theorem pairedMatrixPfaffianOn_pair_expansion (S T : Finset ι) (hT : T ⊆ S)
    (A : Matrix (ι × Fin 2) (ι × Fin 2) ℝ) (hA : A.transpose = -A) (c : ι → ℝ) :
    pairedMatrixPfaffianOn S (A+∑ i ∈ T, c i • pairedSkewEdge i) =
      ∑ U ∈ T.powerset, (∏ i ∈ U, c i) * pairedMatrixPfaffianOn (S \ U) A := by
  induction T using Finset.induction_on generalizing S with
  | empty => simp
  | @insert a T ha ih =>
      have haS := hT (Finset.mem_insert_self _ _)
      have hT' : T ⊆ S := fun i hi => hT (Finset.mem_insert_of_mem hi)
      have hTe : T ⊆ S.erase a := fun i hi =>
        Finset.mem_erase.mpr ⟨fun he => ha (he ▸ hi),hT' hi⟩
      let B := A+∑ i ∈ T, c i • pairedSkewEdge i
      have hb : B.transpose = -B := by
        simp only [B, transpose_add, hA, transpose_sum, transpose_smul, pairedSkewEdge_skew,
          smul_neg, Finset.sum_neg_distrib, neg_add]
      rw [Finset.sum_insert ha]
      have he : A+(c a • pairedSkewEdge a+∑ i ∈ T,c i • pairedSkewEdge i) =
          B+c a • pairedSkewEdge a := by dsimp only [B]; abel
      rw [he, pairedMatrixPfaffianOn_add_pair S a haS B hb, ih S hT', ih (S.erase a) hTe,
        sum_powerset_of_insert ha, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro U hU
      have haU : a ∉ U := fun hn => ha (Finset.mem_powerset.mp hU hn)
      have hSU : S.erase a \ U = S \ insert a U := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        tauto
      rw [Finset.prod_insert haU, hSU, mul_assoc]

end KacLimitSet2611
