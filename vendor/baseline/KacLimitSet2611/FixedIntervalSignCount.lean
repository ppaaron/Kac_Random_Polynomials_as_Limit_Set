import KacLimitSet2611.GaussianFixedGrid

/-! A deterministic sign grid for a continuous function with at most
one simple zero in each cell and no zero at a grid node. -/
open Set
open scoped BigOperators

namespace KacLimitSet2611

private theorem ncard_interval_zero_add {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a≤b) (hbc : b≤c) (hb : f b≠0)
    (hf : {t | t∈Icc a c ∧ f t=0}.Finite) :
    {t | t∈Icc a c ∧ f t=0}.ncard =
      {t | t∈Icc a b ∧ f t=0}.ncard+{t | t∈Icc b c ∧ f t=0}.ncard := by
  let A := {t | t∈Icc a b ∧ f t=0}
  let B := {t | t∈Icc b c ∧ f t=0}
  let Z := {t | t∈Icc a c ∧ f t=0}
  have hA : A⊆Z := fun t ht => ⟨⟨ht.1.1,ht.1.2.trans hbc⟩,ht.2⟩
  have hB : B⊆Z := fun t ht => ⟨⟨hab.trans ht.1.1,ht.1.2⟩,ht.2⟩
  have he : A∪B=Z := by
    apply Subset.antisymm (union_subset hA hB)
    intro t ht
    by_cases ht' : t≤b
    · exact Or.inl ⟨⟨ht.1.1,ht'⟩,ht.2⟩
    · exact Or.inr ⟨⟨(le_of_not_ge ht'),ht.1.2⟩,ht.2⟩
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro t htA htB
    have ht : t=b := le_antisymm htA.1.2 htB.1.1
    exact hb (ht ▸ htA.2)
  change Z.ncard=A.ncard+B.ncard
  rw [←he]
  exact ncard_union_eq hd (hf.subset hA) (hf.subset hB)

theorem interval_sign_eq_ncard_of_simple_cell {f : ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ} (hab : a≤b) (ha : f a≠0) (hb : f b≠0)
    (hs : {t | t∈Icc a b ∧ f t=0}.Subsingleton)
    (hderiv : ∀ x∈Icc a b, f x=0 → deriv f x≠0) :
    (if f a*f b<0 then (1:ℕ) else 0) = {t | t∈Icc a b ∧ f t=0}.ncard := by
  let A := {t | t∈Icc a b ∧ f t=0}
  by_cases h : A.Nonempty
  · obtain ⟨x,hx⟩ := h
    have hI : x∈Ioo a b := by
      refine ⟨lt_of_le_of_ne hx.1.1 ?_,lt_of_le_of_ne hx.1.2 ?_⟩
      · intro he
        exact ha (he.symm ▸ hx.2)
      · intro he
        exact hb (he ▸ hx.2)
    have hS : A={x} := Subset.antisymm
      (fun _ ht => mem_singleton_iff.mpr (hs ht hx)) (singleton_subset_iff.mpr hx)
    have hm := endpoint_mul_neg_of_unique_simple_zero hf hI hx.2 (hderiv x hx.1 hx.2)
      (fun t ht hz => hs ⟨ht,hz⟩ hx)
    change (if f a*f b<0 then (1:ℕ) else 0)=A.ncard
    rw [if_pos hm,hS,ncard_singleton]
  · have hneg : ¬ f a*f b<0 := by
      intro hprod
      obtain ⟨x,hx,hzero⟩ := exists_zero_Icc_of_endpoint_mul_neg hab hf.continuousOn hprod
      exact h ⟨x,hx,hzero⟩
    change (if f a*f b<0 then (1:ℕ) else 0)=A.ncard
    rw [if_neg hneg,Set.not_nonempty_iff_eq_empty.mp h,ncard_empty]

theorem interval_ncard_eq_sum_sign_grid {f : ℝ → ℝ} (hf : Continuous f)
    (x : ℕ → ℝ) (hx : Monotone x) (N : ℕ)
    (hfin : {t | t∈Icc (x 0) (x N) ∧ f t=0}.Finite)
    (hne : ∀ j≤N, f (x j)≠0)
    (hcell : ∀ j<N, {t | t∈Icc (x j) (x (j+1)) ∧ f t=0}.Subsingleton)
    (hderiv : ∀ j<N, ∀ t∈Icc (x j) (x (j+1)), f t=0 → deriv f t≠0) :
    {t | t∈Icc (x 0) (x N) ∧ f t=0}.ncard =
      ∑ j ∈ Finset.range N, if f (x j)*f (x (j+1))<0 then 1 else 0 := by
  induction N with
  | zero =>
    have he : {t | t∈Icc (x 0) (x 0) ∧ f t=0} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      have ht' := le_antisymm ht.1.2 ht.1.1
      exact hne 0 le_rfl (ht' ▸ ht.2)
    rw [he,ncard_empty,Finset.range_zero,Finset.sum_empty]
  | succ N ih =>
    have hp : {t | t∈Icc (x 0) (x N) ∧ f t=0}.Finite :=
      hfin.subset (fun _ ht => ⟨⟨ht.1.1,ht.1.2.trans (hx (Nat.le_succ _))⟩,ht.2⟩)
    rw [ncard_interval_zero_add (hx (Nat.zero_le N)) (hx (Nat.le_succ N))
      (hne N (Nat.le_succ N)) hfin,Finset.sum_range_succ,
      ih hp (fun j hj => hne j (hj.trans (Nat.le_succ N)))
        (fun j hj => hcell j (hj.trans (Nat.lt_succ_self N)))
        (fun j hj => hderiv j (hj.trans (Nat.lt_succ_self N)))]
    rw [interval_sign_eq_ncard_of_simple_cell hf (hx (Nat.le_succ N))
      (hne N (Nat.le_succ N)) (hne (N+1) le_rfl) (hcell N (Nat.lt_succ_self N))
      (hderiv N (Nat.lt_succ_self N))]

theorem sign_of_close_with_margin {x y ε : ℝ} (hε : 0≤ε) (hx : ε < |x|)
    (hxy : |x-y|≤ε) : (x<0 ↔ y<0) ∧ (0<x ↔ 0<y) := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hxy
  obtain hx' | hx' := lt_abs.mp hx
  · have h₁ : 0<x := hε.trans_lt hx'
    have h₂ : 0<y := by linarith
    simp [h₁,h₂,h₁.not_gt,h₂.not_gt]
  · have h₁ : x<0 := by linarith
    have h₂ : y<0 := by linarith
    simp [h₁,h₂,h₁.not_gt,h₂.not_gt]

end KacLimitSet2611
