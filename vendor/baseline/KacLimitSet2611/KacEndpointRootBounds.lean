import KacLimitSet2611.KacReciprocalTransfer
import KacLimitSet2611.FiniteKacEndpointCover
import KacLimitSet2611.GaussianFiniteWindowTransfer

/-! Deterministic endpoint estimates for an arbitrary finite polynomial.
Initial zero coefficients can be factored out on the positive endpoint boxes. -/
open Set
open scoped BigOperators

namespace KacLimitSet2611

theorem kacEval_factor_first_power {ξ : ℕ → ℝ} {n l : ℕ} (hl : l≤n)
    (hzero : ∀ j < l, ξ j=0) (y : ℝ) :
    kacEval ξ n y=y^l*kacEval (fun j => ξ (l+j)) (n-l) y := by
  unfold kacEval
  rw [show n+1=l+(n-l+1) by omega,Finset.sum_range_add]
  have hsum : (∑ j ∈ Finset.range l, ξ j*y^j)=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hzero j (Finset.mem_range.mp hj),zero_mul]
  rw [hsum,zero_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [pow_add]
  ring

private theorem abs_shifted_prefix_le {ξ : ℕ → ℝ} {n l : ℕ} {H : ℝ} (hl : l≤n)
    (hzero : ∀ j < l, ξ j=0)
    (h : ∀ k ≤ n+1, |∑ j ∈ Finset.range k, ξ j|≤H) :
    ∀ k ≤ n-l+1, |∑ j ∈ Finset.range k, ξ (l+j)|≤H := by
  intro k hk
  have hsum : (∑ j ∈ Finset.range l, ξ j)=0 :=
    Finset.sum_eq_zero (fun j hj => hzero j (Finset.mem_range.mp hj))
  have h' := h (l+k) (by omega)
  rwa [Finset.sum_range_add,hsum,zero_add] at h'

theorem kacEval_small_of_endpointBox_rootCount {n j k : ℕ} {ξ : ℕ → ℝ} {H : ℝ}
    (hP : kacPolynomial ξ n≠0) (hs : finiteKacEndpointScale n j < 1) (hH : 0≤H)
    (hpartial : ∀ l ≤ n+1, |∑ i ∈ Finset.range l, ξ i|≤H)
    (hk : k ≤ realRootCount (kacPolynomial ξ n) (finiteKacEndpointBox n j))
    {y : ℝ} (hy : y ∈ finiteKacEndpointBox n j) :
    |kacEval ξ n y| ≤ (4*Real.exp 1*H)*(1/2:ℝ)^k := by
  classical
  have h : ∃ l ≤ n, ξ l≠0 := by
    by_contra! h
    exact hP ((kacPolynomial_eq_zero_iff ξ n).mpr h)
  let l := Nat.find h
  let η (i : ℕ) := ξ (l+i)
  let m := n-l
  have hl : l≤n := (Nat.find_spec h).1
  have hη : η 0≠0 := by simpa only [η,add_zero] using (Nat.find_spec h).2
  have hzero (i : ℕ) (hi : i<l) : ξ i=0 := by
    apply not_not.mp
    intro hne
    exact Nat.find_min h hi ⟨hi.le.trans hl,hne⟩
  have hprefix := abs_shifted_prefix_le hl hzero hpartial
  have hmem (x : ℝ) (hx : x ∈ finiteKacEndpointBox n j) : 0<x ∧ x≤1 :=
    ⟨(sub_pos.mpr hs).trans_le hx.1, (finiteKacEndpointBox_subset n j j le_rfl hx).2⟩
  have he (x : ℝ) : kacEval ξ n x=x^l*kacEval η m x := kacEval_factor_first_power hl hzero x
  have hroots : {x | x ∈ finiteKacEndpointBox n j ∧ kacEval ξ n x=0} =
      {x | x ∈ finiteKacEndpointBox n j ∧ kacEval η m x=0} := by
    ext x
    change (x ∈ finiteKacEndpointBox n j ∧ kacEval ξ n x=0) ↔ _
    rw [he]
    constructor
    · exact fun ⟨hx,hz⟩ => ⟨hx,(mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (hmem x hx).1.ne')⟩
    · exact fun ⟨hx,hz⟩ => ⟨hx,mul_eq_zero.mpr (Or.inr hz)⟩
  rw [realRootCount_eq_ncard_kacEval_of_ne_zero hP,hroots] at hk
  have hh : |kacEval η m y| ≤ (4*Real.exp 1*H)*(1/2:ℝ)^k := by
    cases j with
    | zero =>
      have hinc : finiteKacEndpointBox n 0 ⊆ Icc (1-1/((m:ℝ)+1)) 1 := by
        rw [finiteKacEndpointBox_zero]
        apply Icc_subset_Icc _ le_rfl
        apply sub_le_sub_left
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        have hmn : (m:ℝ)≤n := Nat.cast_le.mpr (Nat.sub_le _ _)
        linarith
      have hsub : {x | x∈finiteKacEndpointBox n 0 ∧ kacEval η m x=0} ⊆
          {x | x∈Icc (1-1/((m:ℝ)+1)) 1 ∧ kacEval η m x=0} :=
        fun _ hx => ⟨hinc hx.1,hx.2⟩
      have hfin : {x | x∈Icc (1-1/((m:ℝ)+1)) 1 ∧ kacEval η m x=0}.Finite :=
        (Polynomial.finite_setOf_isRoot (kacPolynomial_ne_zero_of_constant hη m)).subset
          (fun x hx => by change (kacPolynomial η m).eval x=0; rw [kacPolynomial_eval]; exact hx.2)
      exact kacEval_small_of_final_endpoint_box_roots hH hη hprefix
        (hk.trans (Set.ncard_le_ncard hsub hfin)) (hinc hy)
    | succ j =>
      have hbox : finiteKacEndpointBox n (j+1) =
          Icc (1-finiteKacEndpointScale n (j+1))
            (1-finiteKacEndpointScale n (j+1)+finiteKacEndpointScale n (j+1)/4) := by
        unfold finiteKacEndpointBox finiteKacEndpointWidth
        rw [if_neg (Nat.succ_ne_zero _)]
      rw [hbox] at hk hy
      exact kacEval_small_of_endpoint_box_roots (finiteKacEndpointScale_pos _ _) hs.le hH hη hprefix hk hy
  obtain ⟨hy₀,hy₁⟩ := hmem y hy
  rw [he,abs_mul,abs_of_nonneg (pow_nonneg hy₀.le _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hy₀.le hy₁)).trans hh

theorem realRootCount_endpoint_cover_le (ξ : ℕ → ℝ) (n M : ℕ)
    {r : ℝ} (hr : 1-finiteKacEndpointScale n M≤r) :
    realRootCount (kacPolynomial ξ n) (Icc r 1) ≤
      ∑ j : Fin (M+1), realRootCount (kacPolynomial ξ n) (finiteKacEndpointBox n j) := by
  classical
  let P := kacPolynomial ξ n
  let S (j : Fin (M+1)) := {x | x ∈ finiteKacEndpointBox n j ∧ P.IsRoot x}
  by_cases h : P=0
  · simp only [P] at h
    simp [h,realRootCount_zero]
  have hsub : {x | x∈Icc r 1 ∧ P.IsRoot x} ⊆ ⋃ j ∈ (Finset.univ : Finset (Fin (M+1))), S j := by
    rintro x ⟨hx,hz⟩
    obtain ⟨j,hj,hxj⟩ := finiteKacEndpointBox_cover (show x ∈ Icc (1-finiteKacEndpointScale n M) 1
      from ⟨hr.trans hx.1,hx.2⟩)
    exact mem_iUnion₂.mpr ⟨⟨j,Nat.lt_succ_of_le hj⟩,Finset.mem_univ _,hxj,hz⟩
  have hf : (⋃ j ∈ (Finset.univ : Finset (Fin (M+1))), S j).Finite :=
    (Polynomial.finite_setOf_isRoot h).subset (fun _ hx => (mem_iUnion₂.mp hx).choose_spec.choose_spec.2)
  change realRootCount P (Icc r 1) ≤ ∑ j : Fin (M+1), realRootCount P _
  simp only [realRootCount_eq_ncard_isRoot h]
  exact (ncard_le_ncard hsub hf).trans (Finset.set_ncard_biUnion_le _ _)

theorem realRootCount_endpoint_reflect (n : ℕ) (ξ : ℕ → ℝ) (r : ℝ) :
    realRootCount (kacPolynomial ξ n) (Icc (-1) (-r)) =
      realRootCount (kacPolynomial (alternatingKacCoefficients ξ) n) (Icc r 1) := by
  let η := alternatingKacCoefficients ξ
  have he : kacPolynomial ξ n=0 ↔ kacPolynomial η n=0 := by
    rw [kacPolynomial_eq_zero_iff,kacPolynomial_eq_zero_iff]
    constructor
    · exact fun h j hj => mul_eq_zero.mpr (Or.inr (h j hj))
    · intro h j hj
      exact (mul_eq_zero.mp (h j hj)).resolve_left (pow_ne_zero _ (by norm_num))
  by_cases h : kacPolynomial ξ n=0
  · rw [h,he.mp h,realRootCount_zero,realRootCount_zero]
  rw [realRootCount_eq_ncard_kacEval_of_ne_zero h,
    realRootCount_eq_ncard_kacEval_of_ne_zero (fun hz => h (he.mpr hz))]
  exact finiteKacEvalRootCount_reflect n ξ r

end KacLimitSet2611
