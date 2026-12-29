import KacLimitSet2611.ReflectedResetBlock
import KacLimitSet2611.IndependentBlockLimsup

/-! Positive-probability reset blocks for a reflected iid walk. -/
open Set MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open scoped ENNReal

namespace KacLimitSet2611

/-- Consecutive nonoverlapping blocks of a mutually independent sequence
are jointly independent. -/
theorem iIndepFun_consecutive_blocks {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → E}
    (hm : ∀ i, Measurable (Z i)) (hi : iIndepFun Z μ) (k : ℕ) :
    iIndepFun (fun n ω (i : Fin k) => Z (n*k+i.val) ω) μ := by
  let X := fun n (i : Fin k) => Z (n*k+i.val)
  have hinj : Function.Injective (fun p : (n : ℕ) × Fin k => p.1*k+p.2.val) := by
    rintro ⟨n,i⟩ ⟨m,j⟩ h
    simp only at h
    have hk : 0 < k := (Nat.zero_le i.val).trans_lt i.isLt
    have hdiv (n : ℕ) (a : Fin k) : (n*k+a.val)/k=n := by
      rw [Nat.mul_comm n k,Nat.mul_add_div hk,Nat.div_eq_of_lt a.isLt,add_zero]
    have hn := congrArg (· / k) h
    change (n*k+i.val)/k=(m*k+j.val)/k at hn
    rw [hdiv,hdiv] at hn
    subst m
    congr 1
    apply Fin.ext
    omega
  have hflat : iIndepFun (fun p : (n : ℕ) × Fin k => X p.1 p.2) μ := hi.precomp hinj
  have hrow (n : ℕ) : iIndepFun (X n) μ :=
    hflat.precomp (g:=fun i => ⟨n,i⟩) (fun _ _ h => by simpa using h)
  have hmeas (n : ℕ) (i : Fin k) : Measurable (X n i) := hm _
  haveI : ∀ n i, IsProbabilityMeasure (μ.map (X n i)) :=
    fun n i => isProbabilityMeasure_map (hmeas n i).aemeasurable
  haveI : ∀ n, IsProbabilityMeasure (μ.map (fun ω i => X n i ω)) := fun n =>
    isProbabilityMeasure_map (measurable_pi_lambda _ (hmeas n)).aemeasurable
  let curry := MeasurableEquiv.piCurry (fun (_ : ℕ) (_ : Fin k) => E)
  have heq : curry ∘ (fun ω (p : (n : ℕ) × Fin k) => X p.1 p.2 ω) =
      (fun ω n i => X n i ω) := rfl
  change iIndepFun (fun n ω i => X n i ω) μ
  have hflatMap := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun p : (n : ℕ) × Fin k => hmeas p.1 p.2)).mp hflat
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun n => measurable_pi_lambda _ (hmeas n)),
    ← heq, ← Measure.map_map curry.measurable
      (measurable_pi_lambda _ (fun p : (n : ℕ) × Fin k => hmeas p.1 p.2))]
  change map curry
    (μ.map (fun ω (p : (n : ℕ) × Fin k) => X p.1 p.2 ω)) = _
  rw [hflatMap]
  rw [show curry=MeasurableEquiv.piCurry (fun (_ : ℕ) (_ : Fin k) => E) from rfl,
    infinitePi_map_piCurry (fun n i => μ.map (X n i))]
  congrm infinitePi (fun n => ?_)
  exact ((iIndepFun_iff_map_fun_eq_infinitePi_map (hmeas n)).mp (hrow n)).symm

private def resetCone (r : ℝ) (m : ℕ) (j : Fin (2*m)) : Set (ℝ × ℝ) :=
  if j.val < m then horizontalResetCone r else verticalResetCone r

private theorem measurableSet_resetCone (r : ℝ) (m : ℕ) (j : Fin (2*m)) :
    MeasurableSet (resetCone r m j) := by
  unfold resetCone
  split_ifs
  · exact measurableSet_horizontalResetCone r
  · exact measurableSet_verticalResetCone r

private theorem mem_reflectedResetBlock_iff {r : ℝ} {m : ℕ} {Z : ℕ → ℝ × ℝ} :
    Z ∈ reflectedResetBlock r m ↔ ∀ j : Fin (2*m), Z j.val ∈ resetCone r m j := by
  constructor
  · rintro ⟨hH,hV⟩ j
    by_cases h : j.val < m
    · simpa only [resetCone,if_pos h] using hH j.val h
    · have hj : j.val-m < m := by have := j.isLt; omega
      simpa only [resetCone,if_neg h,Nat.add_sub_of_le (le_of_not_gt h)] using hV (j.val-m) hj
  · intro h
    constructor
    · intro i hi
      have he := h ⟨i,by omega⟩
      simpa only [resetCone,if_pos hi] using he
    · intro i hi
      have he := h ⟨m+i,by omega⟩
      simpa only [resetCone,if_neg (by omega : ¬ m+i < m)] using he

theorem iid_reflectedResetBlock_positive {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ℕ → Ω → ℝ × ℝ}
    (hi : iIndepFun Z μ) (hid : ∀ n, IdentDistrib (Z n) (Z 0) μ μ) {r : ℝ}
    (hpH : 0 < μ ((Z 0) ⁻¹' horizontalResetCone r))
    (hpV : 0 < μ ((Z 0) ⁻¹' verticalResetCone r)) (m : ℕ) :
    0 < μ {ω | (fun j => Z j ω) ∈ reflectedResetBlock r m} := by
  let Y := fun (j : Fin (2*m)) => Z j.val
  have hY : iIndepFun Y μ := hi.precomp Fin.val_injective
  have he : {ω | (fun j => Z j ω) ∈ reflectedResetBlock r m} =
      ⋂ j ∈ (Finset.univ : Finset (Fin (2*m))), Y j ⁻¹' resetCone r m j := by
    ext ω
    simp only [mem_setOf_eq,mem_reflectedResetBlock_iff,mem_iInter,Finset.mem_univ,true_implies,Y,
      mem_preimage]
  rw [he,hY.measure_inter_preimage_eq_mul Finset.univ
    (sets:=resetCone r m) (fun j _ => measurableSet_resetCone r m j)]
  apply pos_of_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  apply ne_of_gt
  rw [(hid j.val).measure_mem_eq (measurableSet_resetCone r m j)]
  unfold resetCone
  split_ifs <;> assumption

theorem ae_frequent_reflectedResetBlocks {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ × ℝ}
    (hm : ∀ n, Measurable (Z n)) (hi : iIndepFun Z μ)
    (hid : ∀ n, IdentDistrib (Z n) (Z 0) μ μ) {r : ℝ}
    (hpH : 0 < μ ((Z 0) ⁻¹' horizontalResetCone r))
    (hpV : 0 < μ ((Z 0) ⁻¹' verticalResetCone r)) (m : ℕ) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, (fun j => Z (n*(2*m)+j) ω) ∈ reflectedResetBlock r m := by
  let E := fun n => {ω | (fun j => Z (n*(2*m)+j) ω) ∈ reflectedResetBlock r m}
  let Y := fun n ω (j : Fin (2*m)) => Z (n*(2*m)+j.val) ω
  let S := ⋂ j, (fun x : Fin (2*m) → ℝ × ℝ => x j) ⁻¹' resetCone r m j
  have hmS : MeasurableSet S := MeasurableSet.iInter fun j =>
    (measurableSet_resetCone r m j).preimage (measurable_pi_apply j)
  have he : E = fun n => Y n ⁻¹' S := by
    funext n
    ext ω
    simp [E,Y,S,mem_reflectedResetBlock_iff]
  have hme (n : ℕ) : MeasurableSet (E n) := by
    rw [he]
    exact hmS.preimage (measurable_pi_lambda _ fun j => hm (n*(2*m)+j.val))
  have hE : iIndepSet E μ := by
    rw [he]
    apply (iIndepSet_iff_meas_biInter
      (fun n => hmS.preimage (measurable_pi_lambda _ fun j => hm (n*(2*m)+j.val)))).mpr
    intro I
    exact (iIndepFun_consecutive_blocks hm hi (2*m)).measure_inter_preimage_eq_mul I
      (sets:=fun _ => S) (fun _ _ => hmS)
  have heq (n : ℕ) : μ (E n) =
      μ {ω | (fun j => Z j ω) ∈ reflectedResetBlock r m} :=
    (identDistrib_iid_tail hi hid (n*(2*m))).measure_mem_eq (measurableSet_reflectedResetBlock r m)
  have hp := iid_reflectedResetBlock_positive hi hid hpH hpV m
  have hsum : ∑' n, μ (E n) = ⊤ := by
    simp_rw [heq]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hp.ne'
  exact ae_frequently_mem_of_independent_divergence hme hE hsum

theorem iid_reflectedWalk_resetBlock_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ℕ → Ω → ℝ × ℝ}
    (hm : ∀ n, Measurable (Z n)) (hi : iIndepFun Z μ)
    (hid : ∀ n, IdentDistrib (Z n) (Z 0) μ μ) {r L : ℝ} (hr : 0 ≤ r)
    {n m : ℕ} (hL : L ≤ (m:ℝ)*r) {D : Set (ℝ × ℝ)} (hD : MeasurableSet D)
    (hsub : ∀ w ∈ D, w.1 ≤ L ∧ w.2 ≤ L) :
    μ {ω | reflectedWalk (fun j => Z j ω) n ∈ D} *
      μ {ω | (fun j => Z j ω) ∈ reflectedResetBlock r m} ≤
    μ {ω | reflectedWalk (fun j => Z j ω) (n+m+m) = (0,0)} := by
  have hid' := (identDistrib_iid_tail hi hid n).measure_mem_eq (measurableSet_reflectedResetBlock r m)
  have hmul := (indep_reflectedWalk_tail hm hi n).measure_inter_preimage_eq_mul _ _ hD
    (measurableSet_reflectedResetBlock r m)
  change μ ((fun ω => reflectedWalk (fun j => Z j ω) n) ⁻¹' D) *
    μ ((fun ω j => Z j ω) ⁻¹' reflectedResetBlock r m) ≤ _
  rw [← hid',← hmul]
  apply measure_mono
  intro ω hω
  exact reflectedWalk_eq_zero_of_resetBlock hr hL (hsub _ hω.1) hω.2

end KacLimitSet2611

