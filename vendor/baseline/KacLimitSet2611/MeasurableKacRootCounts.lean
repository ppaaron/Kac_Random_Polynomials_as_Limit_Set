import KacLimitSet2611.CompactZeroCount
import KacLimitSet2611.KacReciprocalTransfer
import KacLimitSet2611.LowerLimit

/-! Measurability of the polynomial counts used when removing a coupling.
The zero polynomial has count zero on each set. -/
open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace KacLimitSet2611

theorem measurable_kacEval_coefficients (n : ℕ) (x : ℝ) :
    Measurable (fun ξ : ℕ → ℝ => kacEval ξ n x) := by
  unfold kacEval
  exact Finset.measurable_sum _ (fun j _ =>
    (show Measurable (fun ξ : ℕ → ℝ => ξ j) from measurable_pi_apply j).mul_const _)

theorem measurableSet_kacPolynomial_eq_zero (n : ℕ) :
    MeasurableSet {ξ : ℕ → ℝ | kacPolynomial ξ n = 0} := by
  have h : {ξ : ℕ → ℝ | kacPolynomial ξ n = 0} =
      ⋂ j : Fin (n+1), {ξ : ℕ → ℝ | ξ j = 0} := by
    ext ξ
    simp only [mem_setOf_eq,mem_iInter]
    rw [kacPolynomial_eq_zero_iff]
    exact ⟨fun h j => h j (Nat.le_of_lt_succ j.isLt), fun h j hj => h ⟨j,Nat.lt_succ_of_le hj⟩⟩
  rw [h]
  exact MeasurableSet.iInter (fun j => (measurable_pi_apply j.val) (measurableSet_singleton 0))

theorem measurable_realRootCount_kacPolynomial_of_isCompact (n : ℕ) {S : Set ℝ}
    (hS : IsCompact S) : Measurable (fun ξ : ℕ → ℝ => realRootCount (kacPolynomial ξ n) S) := by
  classical
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let X (x : S) (ξ : ℕ → ℝ) : ℝ := if kacPolynomial ξ n=0 then 1 else kacEval ξ n x
  have hc (ξ : ℕ → ℝ) : Continuous (fun x => X x ξ) := by
    by_cases h : kacPolynomial ξ n=0
    · simpa only [X,if_pos h] using (continuous_const : Continuous (fun _ : S => (1:ℝ)))
    · simp only [X,if_neg h,kacEval]
      exact continuous_finset_sum _ (fun j _ => continuous_const.mul (continuous_subtype_val.pow j))
  have hm (x : S) : Measurable (X x) :=
    measurable_const.ite (measurableSet_kacPolynomial_eq_zero n) (measurable_kacEval_coefficients n x)
  have he (ξ : ℕ → ℝ) (h : kacPolynomial ξ n ≠ 0) :
      Subtype.val '' {x : S | X x ξ = 0} = {x | x ∈ S ∧ (kacPolynomial ξ n).IsRoot x} := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      refine ⟨u.property,?_⟩
      change (kacPolynomial ξ n).eval (u:ℝ)=0
      rw [kacPolynomial_eval]
      simpa only [X,if_neg h,mem_setOf_eq] using hu
    · rintro ⟨hu,hz⟩
      refine ⟨⟨x,hu⟩,?_,rfl⟩
      change (kacPolynomial ξ n).eval x=0 at hz
      simpa only [X,if_neg h,mem_setOf_eq,kacPolynomial_eval] using hz
  have hf (ξ : ℕ → ℝ) : {x : S | X x ξ = 0}.Finite := by
    by_cases h : kacPolynomial ξ n=0
    · simp [X,h]
    · apply Set.Finite.of_finite_image (f := (Subtype.val : S → ℝ))
      · rw [he ξ h]
        exact (Polynomial.finite_setOf_isRoot h).subset (fun _ hx => hx.2)
      · exact Subtype.val_injective.injOn
  convert measurable_compact_zero_count X hc hm hf using 1
  funext ξ
  by_cases h : kacPolynomial ξ n=0
  · simp [X,h,realRootCount_zero]
  · rw [realRootCount_eq_ncard_isRoot h,←he ξ h,ncard_image_of_injective _ Subtype.val_injective]

theorem measurable_realRootCount_kacPolynomial_of_iUnion_compact (n : ℕ)
    (S : ℕ → Set ℝ) (hS : ∀ i, IsCompact (S i)) (hmono : Monotone S) :
    Measurable (fun ξ : ℕ → ℝ => realRootCount (kacPolynomial ξ n) (⋃ i, S i)) := by
  apply measurable_of_Ici
  intro k
  have he : {ξ : ℕ → ℝ | k ≤ realRootCount (kacPolynomial ξ n) (⋃ i, S i)} =
      ⋃ i, {ξ : ℕ → ℝ | k ≤ realRootCount (kacPolynomial ξ n) (S i)} := by
    ext ξ
    simp only [mem_setOf_eq,mem_iUnion]
    let p := kacPolynomial ξ n
    classical
    let R := p.roots.toFinset.filter (fun x => x ∈ ⋃ i, S i)
    constructor
    · intro hk
      have hx (x : ℝ) (hx : x ∈ R) : ∀ᶠ i in atTop, x ∈ S i := by
        obtain ⟨i,hi⟩ := mem_iUnion.mp (Finset.mem_filter.mp hx).2
        exact (eventually_ge_atTop i).mono (fun j hj => hmono hj hi)
      obtain ⟨i,hi⟩ := ((Finset.eventually_all R).mpr hx).exists
      refine ⟨i,hk.trans ?_⟩
      unfold realRootCount
      apply Finset.card_le_card
      intro x hx'
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx').1,hi _ hx'⟩
    · rintro ⟨i,hi⟩
      exact hi.trans (realRootCount_mono _ (subset_iUnion S i))
  change MeasurableSet {ξ : ℕ → ℝ | k ≤ realRootCount (kacPolynomial ξ n) (⋃ i, S i)}
  rw [he]
  exact MeasurableSet.iUnion (fun i =>
    measurableSet_le measurable_const (measurable_realRootCount_kacPolynomial_of_isCompact n (hS i)))

theorem measurable_realRootCount_kacPolynomial_univ (n : ℕ) :
    Measurable (fun ξ : ℕ → ℝ => realRootCount (kacPolynomial ξ n) univ) := by
  let S (k : ℕ) := Icc (-(k:ℝ)) (k:ℝ)
  have hmono : Monotone S := fun i j hij =>
    Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr hij)) (Nat.cast_le.mpr hij)
  have he : (⋃ k, S k) = univ := by
    ext x
    simp only [mem_iUnion,mem_univ,iff_true]
    obtain ⟨k,hk⟩ := exists_nat_ge |x|
    exact ⟨k, abs_le.mp (hk : |x|≤(k:ℝ))⟩
  rw [←he]
  exact measurable_realRootCount_kacPolynomial_of_iUnion_compact n S (fun _ => isCompact_Icc) hmono

theorem measurable_realRootCount_kacPolynomial_exterior (n : ℕ) :
    Measurable (fun ξ : ℕ → ℝ => realRootCount (kacPolynomial ξ n) {x | 1 < |x|}) := by
  have he (ξ : ℕ → ℝ) : realRootCount (kacPolynomial ξ n) {x | 1 < |x|} =
      realRootCount (kacPolynomial ξ n) univ-realRootCount (kacPolynomial ξ n) (Icc (-1) 1) := by
    rw [realRootCount_inner_add_exterior,Nat.add_sub_cancel_left]
  simp only [he]
  exact (measurable_realRootCount_kacPolynomial_univ n).sub
    (measurable_realRootCount_kacPolynomial_of_isCompact n isCompact_Icc)

theorem measurable_normalizedRootCount_univ (n : ℕ) :
    Measurable (fun ξ : ℕ → ℝ => normalizedRootCount ξ univ n) :=
  ((Measurable.of_discrete : Measurable (fun k : ℕ => (k:ℝ))).comp
    (measurable_realRootCount_kacPolynomial_univ n)).div_const _

theorem measurable_normalizedRootCount_exterior (n : ℕ) :
    Measurable (fun ξ : ℕ → ℝ => normalizedRootCount ξ {x | 1 < |x|} n) :=
  ((Measurable.of_discrete : Measurable (fun k : ℕ => (k:ℝ))).comp
    (measurable_realRootCount_kacPolynomial_exterior n)).div_const _

end KacLimitSet2611
