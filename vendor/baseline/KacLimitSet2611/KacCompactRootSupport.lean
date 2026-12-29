import KacLimitSet2611.KacOriginDeterministicBound
import KacLimitSet2611.KacSupportSampling

/-! Compact root counts exceeding the deterministic threshold force
every coefficient among the first prescribed nonzero terms to be small. -/
open Filter Set Finset
open scoped Topology BigOperators

namespace KacLimitSet2611

theorem mem_kacActiveIndices {j n : ℕ} {ξ : ℕ → ℝ} :
    j ∈ kacActiveIndices n ξ ↔ j<n ∧ ξ j ≠ 0 := by
  classical
  rw [kacActiveIndices,Finset.mem_filter,Finset.mem_range]

theorem realRootCount_positive_le_activeIndices (ξ : ℕ → ℝ) (n : ℕ) (r : ℝ) :
    realRootCount (kacPolynomial ξ n) (Set.Ioc 0 r) ≤ (kacActiveIndices (n+1) ξ).card := by
  classical
  let S := kacActiveIndices (n+1) ξ
  by_cases h₀ : S.Nonempty
  · let J := S.max' h₀
    let T := S.erase J
    let η := kacEulerEliminate T ξ
    have hJ : J ∈ S := Finset.max'_mem _ _
    have hξJ := mem_kacActiveIndices.mp hJ
    have hJn : J≤n := Nat.le_of_lt_succ hξJ.1
    have hJT : J∉T := Finset.notMem_erase _ _
    have hηJ : η J ≠ 0 := by
      unfold η kacEulerEliminate
      apply mul_ne_zero _ hξJ.2
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      have hn := (Finset.mem_erase.mp hj).1
      exact sub_ne_zero.mpr (by exact_mod_cast hn.symm)
    have hz (j : ℕ) (hj : j≤n) (h : j≠J) : η j=0 := by
      unfold η kacEulerEliminate
      by_cases hh : ξ j=0
      · exact mul_eq_zero.mpr (Or.inr hh)
      · exact mul_eq_zero.mpr (Or.inl (Finset.prod_eq_zero
          (Finset.mem_erase.mpr ⟨h,mem_kacActiveIndices.mpr ⟨Nat.lt_succ_of_le hj,hh⟩⟩)
          (sub_self ((j:ℝ)))))
    have hQ : kacPolynomial η n ≠ 0 := by
      intro h
      exact hηJ ((kacPolynomial_eq_zero_iff _ _).mp h J hJn)
    have he (x : ℝ) : kacEval η n x = η J*x^J := by
      unfold kacEval
      apply Finset.sum_eq_single J
      · intro j hj h
        rw [hz j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) h,zero_mul]
      · exact fun h => False.elim (h (Finset.mem_range.mpr hξJ.1))
    have hcount : realRootCount (kacPolynomial η n) (Set.Ioc 0 r) = 0 := by
      rw [realRootCount_eq_ncard_kacEval_of_ne_zero hQ]
      have hk : {x | x ∈ Set.Ioc 0 r ∧ kacEval η n x = 0} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hx,h⟩
        exact mul_ne_zero hηJ (pow_ne_zero _ hx.1.ne') ((he x).symm.trans h)
      change {x | x ∈ Set.Ioc 0 r ∧ kacEval η n x = 0}.ncard = 0
      rw [hk,Set.ncard_empty]
    have h := realRootCount_le_eulerEliminate_add_card T ξ n r hJn hξJ.2 hJT
    change _ ≤ realRootCount (kacPolynomial η n) (Set.Ioc 0 r) + T.card at h
    rw [hcount,zero_add] at h
    exact h.trans (Finset.card_erase_le)
  · have hp : kacPolynomial ξ n = 0 := by
      rw [kacPolynomial_eq_zero_iff]
      intro j hj
      by_contra hn
      exact h₀ ⟨j,mem_kacActiveIndices.mpr ⟨Nat.lt_succ_of_le hj,hn⟩⟩
    rw [hp,realRootCount_zero]
    exact Nat.zero_le _

theorem card_kacActiveIndices_lt_of_mem_first {ξ : ℕ → ℝ} {n k J : ℕ}
    (hJ : J ∈ firstKacSupportIndices k (kacActiveIndices n ξ)) :
    (kacActiveIndices J ξ).card < k := by
  classical
  let S := kacActiveIndices n ξ
  let L := S.sort (· ≤ ·)
  change J ∈ (L.take k).toFinset at hJ
  obtain ⟨a,ha,he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hJ)
  have ha' : a < L.length := by rw [List.length_take] at ha; omega
  have hak : a < k := by rw [List.length_take] at ha; omega
  have hej : L[a]=J := by simpa only [List.getElem_take] using he
  have hJS : J ∈ S := (Finset.mem_sort _).mp (hej ▸ List.getElem_mem ha')
  have hJlt := (mem_kacActiveIndices.mp hJS).1
  have hsub : kacActiveIndices J ξ ⊆ firstKacSupportIndices a S := by
    intro j hj
    have hx := mem_kacActiveIndices.mp hj
    have hjS : j∈S := mem_kacActiveIndices.mpr ⟨hx.1.trans hJlt,hx.2⟩
    have hjL : j ∈ L := (Finset.mem_sort (fun x y : ℕ => x≤y)).mpr hjS
    obtain ⟨b,hb,heb⟩ := List.mem_iff_getElem.mp hjL
    have hlt : b<a := by
      by_contra! hba
      have hs : L.Pairwise (fun x y : ℕ => x≤y) := S.pairwise_sort _
      rcases eq_or_lt_of_le hba with rfl | hba'
      · exact hx.1.ne (heb.symm.trans hej)
      · have h : L[a] ≤ L[b] := List.pairwise_iff_getElem.mp hs a b ha' hb hba'
        rw [hej,heb] at h
        exact (not_le_of_gt hx.1) h
    change j ∈ (L.take a).toFinset
    apply List.mem_toFinset.mpr
    have ht : b < (L.take a).length := by rw [List.length_take]; omega
    exact List.mem_iff_getElem.mpr ⟨b,ht,by simpa only [List.getElem_take] using heb⟩
  have hm := Finset.card_le_card hsub
  rw [card_firstKacSupportIndices] at hm
  exact (hm.trans (min_le_left _ _)).trans_lt hak

noncomputable def kacCompactRootBudget (r R H b : ℝ) (k : ℕ) : ℝ :=
  (k:ℝ)+(Real.log (H/b)+((k:ℝ)+1)*(-Real.log (1-R)))/(-Real.log (r/R))

theorem kacFirstSmallNonzeroEvent_of_compact_roots {ξ : ℕ → ℝ} {n k : ℕ} {r R H b : ℝ}
    (hr : 0<r) (hrR : r<R) (hR : R<1) (hb : 0<b) (hbH : b≤H)
    (hH : ∀ j≤n, |ξ j|≤H)
    (hcount : kacCompactRootBudget r R H b k <
      (realRootCount (kacPolynomial ξ n) (Set.Ioc 0 r):ℝ)) :
    ξ ∈ kacFirstSmallNonzeroEvent (n+1) k b := by
  have hR₀ := hr.trans hrR
  have hD : 0 < -Real.log (r/R) :=
    neg_pos.mpr (Real.log_neg (div_pos hr hR₀) ((div_lt_one hR₀).mpr hrR))
  have hL : 0 ≤ -Real.log (1-R) :=
    (neg_pos.mpr (Real.log_neg (sub_pos.mpr hR) (by linarith only [hR₀]))).le
  have hK : (k:ℝ) ≤ kacCompactRootBudget r R H b k := by
    unfold kacCompactRootBudget
    apply le_add_of_nonneg_right
    apply div_nonneg _ hD.le
    exact add_nonneg (Real.log_nonneg ((le_div_iff₀ hb).mpr (by simpa only [one_mul] using hbH)))
      (mul_nonneg (by positivity) hL)
  have hk : k≤realRootCount (kacPolynomial ξ n) (Set.Ioc 0 r) :=
    Nat.cast_le.mp (hK.trans hcount.le)
  refine ⟨hk.trans (realRootCount_positive_le_activeIndices ξ n r),?_⟩
  intro J hJ
  by_contra! hj
  have hmem := mem_kacActiveIndices.mp (firstKacSupportIndices_subset _ _ hJ)
  have hJn := Nat.le_of_lt_succ hmem.1
  have hcard := card_kacActiveIndices_lt_of_mem_first hJ
  have hc' : ((kacActiveIndices J ξ).card:ℝ)≤k := Nat.cast_le.mpr hcard.le
  have hbound := realRootCount_compact_le_of_nonzero_coefficient hJn hmem.2 hH hr hrR hR
  change (realRootCount (kacPolynomial ξ n) (Set.Ioc 0 r):ℝ) ≤
    kacCompactRootBudget r R H |ξ J| (kacActiveIndices J ξ).card at hbound
  apply (not_lt_of_ge (hbound.trans ?_)) hcount
  unfold kacCompactRootBudget
  apply add_le_add hc'
  apply div_le_div_of_nonneg_right _ hD.le
  apply add_le_add
  · apply Real.log_le_log (div_pos (hb.trans_le hbH) (abs_pos.mpr hmem.2))
    exact div_le_div_of_nonneg_left (hb.trans_le hbH).le hb hj
  · exact mul_le_mul_of_nonneg_right (by linarith only [hc']) hL

end KacLimitSet2611

