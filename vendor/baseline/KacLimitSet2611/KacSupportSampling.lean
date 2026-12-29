import KacLimitSet2611.IidCoefficientSplit
import KacLimitSet2611.KacReciprocalTransfer

/-! A finite product bound for coordinates selected by the support of
the coefficient row. The measure of the zero atom is unrestricted. -/
open MeasureTheory Set Finset
open scoped ENNReal BigOperators

namespace KacLimitSet2611

theorem iidCoefficientMeasure_selected_support_le
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (A : Finset ℕ)
    (T : Finset ℕ → Finset ℕ) (hT : ∀ S ⊆ A, T S ⊆ S)
    {U B : Set ℝ} (hU : MeasurableSet U) (hB : MeasurableSet B)
    (hBU : B ⊆ U) (hν : ν U ≠ 0) (k : ℕ) :
    iidCoefficientMeasure ν
      (⋃ S ∈ A.powerset.filter (fun S => k ≤ (T S).card),
        (A : Set ℕ).pi (fun j => if j ∈ T S then B else if j ∈ S then U else Uᶜ))
      ≤ (ν B / ν U)^k := by
  classical
  let μ := iidCoefficientMeasure ν
  let q := ν B / ν U
  let u (S : Finset ℕ) (j : ℕ) : Set ℝ := if j ∈ S then U else Uᶜ
  let t (S : Finset ℕ) (j : ℕ) : Set ℝ := if j ∈ T S then B else u S j
  let F (S : Finset ℕ) := (A : Set ℕ).pi (u S)
  let E (S : Finset ℕ) := (A : Set ℕ).pi (t S)
  let P := A.powerset
  let P' := P.filter (fun S => k ≤ (T S).card)
  change μ (⋃ S ∈ P', E S) ≤ q^k
  have uq (S : Finset ℕ) (j : ℕ) : MeasurableSet (u S j) := by
    unfold u
    split_ifs
    · exact hU
    · exact hU.compl
  have hq : q ≤ 1 := by
    unfold q
    exact ENNReal.div_le_of_le_mul (by simpa only [one_mul] using measure_mono (μ := ν) hBU)
  have hF (S : Finset ℕ) : MeasurableSet (F S) :=
    (measurableSet_pi A.finite_toSet.countable).mpr (Or.inl (fun j _ => uq S j))
  have hEq (S : Finset ℕ) (hS : S ⊆ A) : μ (E S)=q^(T S).card*μ (F S) := by
    have ht (j : ℕ) : MeasurableSet (t S j) := by
      unfold t
      split_ifs
      · exact hB
      · exact uq S j
    have hh (j : ℕ) (hj : j∈A) :
        ν (t S j) = (if j ∈ T S then q else 1) * ν (u S j) := by
      by_cases h : j ∈ T S
      · simp only [t,h,if_true,u,hT S hS h]
        exact (ENNReal.div_mul_cancel hν (measure_ne_top ν U)).symm
      · simp only [t,h,if_false,one_mul]
    change (Measure.infinitePi (fun _ : ℕ => ν)) ((A : Set ℕ).pi (t S)) =
      _ * (Measure.infinitePi (fun _ : ℕ => ν)) ((A : Set ℕ).pi (u S))
    rw [Measure.infinitePi_pi _ (fun j _ => ht j),
      Measure.infinitePi_pi _ (fun j _ => uq S j), Finset.prod_congr rfl hh, Finset.prod_mul_distrib]
    have ha : A.filter (fun j => j ∈ T S) = T S := by
      ext j
      exact ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨hS (hT S hS h),h⟩⟩
    rw [←Finset.prod_filter,ha,Finset.prod_const]
  have hdis : Set.PairwiseDisjoint (↑P : Set (Finset ℕ)) F := by
    intro S hS V hV hSV
    rw [Function.onFun,Set.disjoint_left]
    intro ξ hξS hξV
    have hSA := Finset.mem_powerset.mp hS
    have hVA := Finset.mem_powerset.mp hV
    have hiff (W : Finset ℕ) (hξ : ξ ∈ F W) (j : ℕ) (hj : j∈A) :
        j∈W ↔ ξ j∈U := by
      have h := hξ j hj
      by_cases hw : j∈W
      · simp only [u,hw,if_true] at h
        exact iff_of_true hw h
      · simp only [u,hw,if_false] at h
        exact iff_of_false hw h
    apply hSV
    ext j
    by_cases hj : j∈A
    · exact (hiff S hξS j hj).trans (hiff V hξV j hj).symm
    · exact iff_of_false (fun h => hj (hSA h)) (fun h => hj (hVA h))
  calc
    _ ≤ ∑ S ∈ P', μ (E S) := measure_biUnion_finset_le _ _
    _ ≤ ∑ S ∈ P', q^k*μ (F S) := by
      apply Finset.sum_le_sum
      intro S hS
      obtain ⟨hSA,hk⟩ := Finset.mem_filter.mp hS
      rw [hEq S (Finset.mem_powerset.mp hSA)]
      exact mul_le_mul_left (pow_le_pow_of_le_one (zero_le q) hq hk) _
    _ = q^k*(∑ S ∈ P', μ (F S)) := (Finset.mul_sum _ _ _).symm
    _ ≤ q^k*(∑ S ∈ P, μ (F S)) := by
      exact mul_le_mul_right (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) _
    _ ≤ q^k := by
      rw [←measure_biUnion_finset hdis (fun S _ => hF S)]
      exact mul_le_of_le_one_right' (prob_le_one)

def firstKacSupportIndices (k : ℕ) (S : Finset ℕ) : Finset ℕ :=
  ((S.sort (· ≤ ·)).take k).toFinset

theorem firstKacSupportIndices_subset (k : ℕ) (S : Finset ℕ) :
    firstKacSupportIndices k S ⊆ S := by
  intro j hj
  exact (Finset.mem_sort _).mp (List.mem_of_mem_take (List.mem_toFinset.mp hj))

theorem card_firstKacSupportIndices (k : ℕ) (S : Finset ℕ) :
    (firstKacSupportIndices k S).card = min k S.card := by
  rw [firstKacSupportIndices,List.toFinset_card_of_nodup ((S.sort_nodup (· ≤ ·)).take (i := k)),
    List.length_take,Finset.length_sort]

noncomputable def kacActiveIndices (n : ℕ) (ξ : ℕ → ℝ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun j => ξ j ≠ 0)

def kacFirstSmallNonzeroEvent (n k : ℕ) (b : ℝ) : Set (ℕ → ℝ) :=
  {ξ | k ≤ (kacActiveIndices n ξ).card ∧
    ∀ j ∈ firstKacSupportIndices k (kacActiveIndices n ξ), |ξ j| < b}

private theorem kacFirstSmallNonzeroEvent_eq_cylinders (n k : ℕ) (b : ℝ) :
    kacFirstSmallNonzeroEvent n k b =
      ⋃ S ∈ (Finset.range n).powerset.filter (fun S => k ≤ (firstKacSupportIndices k S).card),
        ((Finset.range n : Finset ℕ) : Set ℕ).pi (fun j =>
          if j ∈ firstKacSupportIndices k S then {x : ℝ | x≠0 ∧ |x|<b}
          else if j∈S then ({0}ᶜ : Set ℝ) else ({0}ᶜ : Set ℝ)ᶜ) := by
  classical
  let A := Finset.range n
  let T := firstKacSupportIndices k
  let U := ({0}ᶜ : Set ℝ)
  let B := {x : ℝ | x≠0 ∧ |x|<b}
  ext ξ
  constructor
  · rintro ⟨hk,hξ⟩
    let S := kacActiveIndices n ξ
    have hSA : S ⊆ A := Finset.filter_subset _ _
    have hS (j : ℕ) (hj : j∈A) : j∈S ↔ ξ j≠0 := by
      have hj' : j ∈ Finset.range n := hj
      simp only [S,kacActiveIndices,Finset.mem_filter,hj',true_and]
    have hTk : k ≤ (T S).card := by
      change k ≤ (firstKacSupportIndices k S).card
      rw [card_firstKacSupportIndices]
      exact le_min le_rfl hk
    refine mem_iUnion₂.mpr ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSA,hTk⟩,?_⟩
    intro j hj
    change ξ j ∈ (if j∈T S then B else if j∈S then U else Uᶜ)
    split_ifs with ht hs
    · exact ⟨(hS j hj).mp (firstKacSupportIndices_subset k S ht),hξ j ht⟩
    · exact (hS j hj).mp hs
    · exact fun h => hs ((hS j hj).mpr h)
  · intro h
    obtain ⟨S,hS,hξ⟩ := mem_iUnion₂.mp h
    obtain ⟨hSA,hTk⟩ := Finset.mem_filter.mp hS
    have hAS : S ⊆ A := Finset.mem_powerset.mp hSA
    have hmem (j : ℕ) (hj : j∈A) :
        ξ j ∈ (if j∈T S then B else if j∈S then U else Uᶜ) := hξ j hj
    have he : S = kacActiveIndices n ξ := by
      ext j
      rw [show j∈kacActiveIndices n ξ ↔ j∈A ∧ ξ j≠0 from Finset.mem_filter]
      by_cases hj : j∈A
      · simp only [hj,true_and]
        have hx := hmem j hj
        by_cases hT : j∈T S
        · rw [if_pos hT] at hx
          exact iff_of_true (firstKacSupportIndices_subset k S hT) hx.1
        · rw [if_neg hT] at hx
          by_cases hs : j∈S
          · rw [if_pos hs] at hx
            exact iff_of_true hs hx
          · rw [if_neg hs] at hx
            exact iff_of_false hs hx
      · exact iff_of_false (fun h' => hj (hAS h')) (fun h' => hj h'.1)
    change k ≤ (T S).card at hTk
    change k ≤ (kacActiveIndices n ξ).card ∧
      ∀ j ∈ T (kacActiveIndices n ξ), |ξ j|<b
    rw [←he]
    refine ⟨hTk.trans (card_le_card (firstKacSupportIndices_subset k S)),?_⟩
    intro j hj
    have hx := hmem j (hAS (firstKacSupportIndices_subset k S hj))
    rw [if_pos hj] at hx
    exact hx.2

theorem measurableSet_kacFirstSmallNonzeroEvent (n k : ℕ) (b : ℝ) :
    MeasurableSet (kacFirstSmallNonzeroEvent n k b) := by
  rw [kacFirstSmallNonzeroEvent_eq_cylinders]
  apply MeasurableSet.biUnion (Finset.finite_toSet _).countable
  intro S _
  apply (measurableSet_pi (Finset.finite_toSet _).countable).mpr
  refine Or.inl (fun i _ => ?_)
  split_ifs
  · exact (measurableSet_singleton (0:ℝ)).compl.inter
      (measurableSet_lt measurable_id.abs measurable_const)
  · exact (measurableSet_singleton (0:ℝ)).compl
  · exact (measurableSet_singleton (0:ℝ)).compl.compl

theorem iidCoefficientMeasure_first_small_nonzero_le
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν ({0}ᶜ : Set ℝ) ≠ 0)
    (n k : ℕ) (b : ℝ) :
    iidCoefficientMeasure ν (kacFirstSmallNonzeroEvent n k b) ≤
      (ν {x : ℝ | x ≠ 0 ∧ |x| < b} / ν ({0}ᶜ : Set ℝ))^k := by
  let U := ({0}ᶜ : Set ℝ)
  let B := {x : ℝ | x≠0 ∧ |x|<b}
  have hU : MeasurableSet U := (measurableSet_singleton _).compl
  have hB : MeasurableSet B := hU.inter (measurableSet_lt measurable_id.abs measurable_const)
  rw [kacFirstSmallNonzeroEvent_eq_cylinders]
  exact iidCoefficientMeasure_selected_support_le ν (Finset.range n) (firstKacSupportIndices k)
    (fun S _ => firstKacSupportIndices_subset k S) hU hB (fun _ hx => hx.1) hν k

end KacLimitSet2611
