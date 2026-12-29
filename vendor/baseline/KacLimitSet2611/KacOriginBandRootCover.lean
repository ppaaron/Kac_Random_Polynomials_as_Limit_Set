import KacLimitSet2611.KacOriginGeometricBands
import KacLimitSet2611.KacOriginShortRootToJet
import KacLimitSet2611.KacExteriorWindowAssembly
import KacLimitSet2611.KacReciprocalTransfer

/-! The positive and negative reciprocal-origin root sets split into a
fixed compact interval and finitely many logarithmic bands. -/
open Polynomial Set Finset
open scoped BigOperators

namespace KacLimitSet2611

theorem realRootCount_union_finset_le_sum {ι : Type*} (P : Polynomial ℝ)
    (T : Finset ι) (S : ι → Set ℝ) :
    realRootCount P (⋃ i∈T,S i)≤∑ i∈T,realRootCount P (S i) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      simp only [Finset.notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty,Finset.sum_empty,
        nonpos_iff_eq_zero]
      simp [realRootCount]
  | insert i T hi ih =>
      have he : (⋃ j∈insert i T,S j)=S i∪⋃ j∈T,S j := by
        ext x
        simp only [Set.mem_iUnion,Set.mem_union,Finset.mem_insert]
        constructor
        · rintro ⟨j,(h | h),hj⟩
          · exact Or.inl (h ▸ hj)
          · exact Or.inr ⟨j,h,hj⟩
        · rintro (h | ⟨j,hj,h⟩)
          · exact ⟨i,Or.inl rfl,h⟩
          · exact ⟨j,Or.inr hj,h⟩
      rw [he,Finset.sum_insert hi]
      exact (realRootCount_union_le P _ _).trans (Nat.add_le_add_left ih _)

theorem realRootCount_exp_image_le_shortRootCount (ξ : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    realRootCount (kacPolynomial ξ n) ((fun u : ℝ => Real.exp (-u)) '' Icc t (t+t/64))
      ≤ kacLogShortRootCount ξ n t := by
  by_cases h : kacPolynomial ξ n=0
  · simp [h,realRootCount_zero]
  rw [realRootCount_eq_ncard_kacEval_of_ne_zero h]
  have he :
      {y | y∈(fun u : ℝ => Real.exp (-u)) '' Icc t (t+t/64) ∧ kacEval ξ n y=0} =
      (fun u : ℝ => Real.exp (-u)) '' {u∈Icc t (t+t/64) | kacLogCoordinateEval ξ n u=0} := by
    ext y
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,hz⟩
      exact ⟨u,⟨hu,hz⟩,rfl⟩
    · rintro ⟨u,⟨hu,hz⟩,rfl⟩
      exact ⟨⟨u,hu,rfl⟩,hz⟩
  rw [he,Set.ncard_image_of_injective _ (fun _ _ h => neg_injective (Real.exp_injective h))]
  rfl

theorem realRootCount_negImage_eq_alternating (ξ : ℕ → ℝ) (n : ℕ) (A : Set ℝ) :
    realRootCount (kacPolynomial ξ n) ((fun x : ℝ => -x) '' A) =
      realRootCount (kacPolynomial (alternatingKacCoefficients ξ) n) A := by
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
  change {x | x∈(fun x : ℝ => -x) '' A ∧ kacEval ξ n x=0}.ncard =
    {x | x∈A ∧ kacEval η n x=0}.ncard
  have hE :
      {x | x∈(fun x : ℝ => -x) '' A ∧ kacEval ξ n x=0} =
      (fun x : ℝ => -x) '' {x | x∈A ∧ kacEval η n x=0} := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hz⟩
      exact ⟨y,⟨hy,(kacEval_alternating ξ n y).trans hz⟩,rfl⟩
    · rintro ⟨y,⟨hy,hz⟩,rfl⟩
      exact ⟨⟨y,hy,rfl⟩,(kacEval_alternating ξ n y).symm.trans hz⟩
  rw [hE,Set.ncard_image_of_injective _ neg_injective]

theorem realRootCount_positive_reciprocal_bands_le
    (ξ : ℕ → ℝ) (n : ℕ) {a g : ℝ} (ha : 0≤a)
    (hg : 1 < g) (hg₁ : g ≤ 1+1/64) (r₀ : ℕ)
    (hr : r₀ ≤ originLastBand g a) :
    realRootCount (kacPolynomial ξ n)
      (Ioc (Real.exp (-(originBandParameter g r₀))) (Real.tanh a)) ≤
      ∑ r∈Finset.Ioc r₀ (originLastBand g a),kacLogShortRootCount ξ n (originBandParameter g r) := by
  let R := originLastBand g a
  let S (r : ℕ) := (fun u : ℝ => Real.exp (-u)) ''
    Icc (originBandParameter g r) (originBandParameter g r+originBandParameter g r/64)
  have hsub : Ioc (Real.exp (-(originBandParameter g r₀))) (Real.tanh a) ⊆
      ⋃ r∈Finset.Ioc r₀ R,S r := by
    intro y hy
    have hy₀ : 0 < y := (Real.exp_pos _).trans hy.1
    have hLog : -Real.log y < originBandParameter g r₀ := by
      have h := Real.log_lt_log (Real.exp_pos _) hy.1
      rw [Real.log_exp] at h
      linarith only [h]
    have hT := abs_tanh_le_one_sub_exp (show |a|≤a by rw [abs_of_nonneg ha])
    have hy₁ : y≤1-Real.exp (-2*a) := hy.2.trans ((le_abs_self _).trans hT)
    have hLow : Real.exp (-2*a)≤ -Real.log y := by
      linarith only [Real.log_le_sub_one_of_pos hy₀,hy₁]
    have hR := originBandParameter_last_le_exp (a:=a) hg
    have hband := Ico_subset_iUnion_originBands hg.le hg₁ hr
      (show -Real.log y∈Ico (originBandParameter g R) (originBandParameter g r₀) from
        ⟨hR.trans hLow,hLog⟩)
    obtain ⟨r,hr,hy'⟩ := Set.mem_iUnion₂.mp hband
    refine Set.mem_iUnion₂.mpr ⟨r,hr,?_⟩
    exact ⟨-Real.log y,hy',by change Real.exp (-(-Real.log y))=y; rw [neg_neg,Real.exp_log hy₀]⟩
  refine (realRootCount_mono _ hsub).trans ((realRootCount_union_finset_le_sum _ _ _).trans ?_)
  exact Finset.sum_le_sum (fun r _ => realRootCount_exp_image_le_shortRootCount ξ n (originBandParameter g r))

theorem kacReciprocalOriginCount_le_compact_add_bands
    (ξ : ℕ → ℝ) (n : ℕ) {a g : ℝ} (ha : 0≤a)
    (hg : 1 < g) (hg₁ : g ≤ 1+1/64) (r₀ : ℕ)
    (hr : r₀ ≤ originLastBand g a) :
    let Q := reverseKacCoefficients n ξ
    let u := Real.exp (-(originBandParameter g r₀))
    kacReciprocalOriginCount ξ n a ≤
      realRootCount (kacPolynomial Q n) (Icc (-u) u\{0})+
        ((∑ r∈Finset.Ioc r₀ (originLastBand g a),kacLogShortRootCount Q n (originBandParameter g r))+
          (∑ r∈Finset.Ioc r₀ (originLastBand g a),
            kacLogShortRootCount (alternatingKacCoefficients Q) n (originBandParameter g r))) := by
  dsimp only
  let Q := reverseKacCoefficients n ξ
  let u := Real.exp (-(originBandParameter g r₀))
  let S := Ioc u (Real.tanh a)
  let C := Icc (-u) u\({0}:Set ℝ)
  have hs : Icc (-Real.tanh a) (Real.tanh a)\({0}:Set ℝ) ⊆
      C∪(S∪(fun x : ℝ => -x) '' S) := by
    intro x hx
    by_cases hu : x∈Icc (-u) u
    · exact Or.inl ⟨hu,hx.2⟩
    · have h := not_and_or.mp hu
      apply Or.inr
      rcases h with hl | hh
      · right
        refine ⟨-x,?_,neg_neg x⟩
        change u < -x ∧ -x≤Real.tanh a
        exact ⟨by linarith only [lt_of_not_ge hl],by linarith only [hx.1.1]⟩
      · exact Or.inl ⟨lt_of_not_ge hh,hx.1.2⟩
  unfold kacReciprocalOriginCount
  refine (realRootCount_mono _ hs).trans ((realRootCount_union_le _ _ _).trans ?_)
  apply Nat.add_le_add_left
  refine (realRootCount_union_le _ _ _).trans (Nat.add_le_add
    (realRootCount_positive_reciprocal_bands_le Q n ha hg hg₁ r₀ hr) ?_)
  rw [realRootCount_negImage_eq_alternating]
  exact realRootCount_positive_reciprocal_bands_le _ n ha hg hg₁ r₀ hr

end KacLimitSet2611

