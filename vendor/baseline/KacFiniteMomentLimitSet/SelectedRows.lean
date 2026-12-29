import KacLimitSet2611.IndependentBlockLimsup

set_option autoImplicit false

/-! The selected-row step of Lemma 4.4. Independence is stated against the
selector's level events. This avoids an incorrect union over all K rows. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem selected_bad_probability_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (select : Ω → ι) (bad : ι → Set Ω)
    (hselect : ∀ i, MeasurableSet {ω | select ω = i})
    (hind : ∀ i, IndepSet {ω | select ω = i} (bad i) P)
    {c : ℝ} (hbound : ∀ i, P.real (bad i) ≤ c) :
    P.real {ω | ω ∈ bad (select ω)} ≤ c := by
  classical
  let A (i : ι) := {ω | select ω = i}
  have hd : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    exact hij (hi.symm.trans hj)
  have hu : (⋃ i, A i) = univ := by ext ω; simp [A]
  have hsum : (∑ i, P.real (A i)) = 1 := by
    rw [← measureReal_iUnion_fintype hd hselect, hu]
    simp
  have he : {ω | ω ∈ bad (select ω)} = ⋃ i, A i ∩ bad i := by
    ext ω
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]
    constructor
    · exact fun h => ⟨select ω, rfl, h⟩
    · rintro ⟨i, hi, hb⟩
      simpa only [show select ω = i from hi] using hb
  rw [he]
  calc
    _ ≤ ∑ i, P.real (A i ∩ bad i) := measureReal_iUnion_fintype_le _
    _ = ∑ i, P.real (A i) * P.real (bad i) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [A, measureReal_def]
      rw [(hind i).measure_inter_eq_mul, ENNReal.toReal_mul]
    _ ≤ ∑ i, P.real (A i) * c := Finset.sum_le_sum
      (fun i _ => mul_le_mul_of_nonneg_left (hbound i) measureReal_nonneg)
    _ = c := by rw [← Finset.sum_mul, hsum, one_mul]

theorem ae_eventually_no_selected_bad
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : ℕ → Type*} [∀ b, Fintype (ι b)]
    (select : (b : ℕ) → Ω → ι b) (bad : (b : ℕ) → ι b → Set Ω)
    (hselect : ∀ b i, MeasurableSet {ω | select b ω = i})
    (hind : ∀ b i, IndepSet {ω | select b ω = i} (bad b i) P)
    (c : ℕ → ℝ) (hsum : Summable c) (hbound : ∀ b i, P.real (bad b i) ≤ c b) :
    ∀ᵐ ω ∂P, ∀ᶠ b in atTop, ω ∉ bad b (select b ω) := by
  have hdom (b : ℕ) : P.real {ω | ω ∈ bad b (select b ω)} ≤ c b :=
    selected_bad_probability_le (select b) (bad b) (hselect b) (hind b) (hbound b)
  have hS : Summable (fun b => P.real {ω | ω ∈ bad b (select b ω)}) :=
    hsum.of_nonneg_of_le (fun _ => measureReal_nonneg) hdom
  exact KacLimitSet2611.ae_eventually_notMem_of_summable_measureReal hS

/-- A general property survives selection on infinitely many independent hit
blocks once the selected-row exceptional probabilities are summable. -/
theorem ae_frequent_selected_transfer
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : ℕ → Type*} [∀ b, Fintype (ι b)]
    (select : (b : ℕ) → Ω → ι b) (bad : (b : ℕ) → ι b → Set Ω)
    (hselect : ∀ b i, MeasurableSet {ω | select b ω = i})
    (hind : ∀ b i, IndepSet {ω | select b ω = i} (bad b i) P)
    (c : ℕ → ℝ) (hsum : Summable c) (hbound : ∀ b i, P.real (bad b i) ≤ c b)
    (hit : ℕ → Set Ω) (hmeas : ∀ b, MeasurableSet (hit b))
    (hi : iIndepSet hit P) (hdiv : ∑' b, P (hit b) = ⊤)
    (target : ℕ → Ω → Prop)
    (htransfer : ∀ b ω, ω ∈ hit b → ω ∉ bad b (select b ω) → target b ω) :
    ∀ᵐ ω ∂P, ∃ᶠ b in atTop, target b ω := by
  filter_upwards [KacLimitSet2611.ae_frequently_mem_of_independent_divergence hmeas hi hdiv,
    ae_eventually_no_selected_bad select bad hselect hind c hsum hbound] with ω hh hb
  exact (hh.and_eventually hb).mono (fun b h => htransfer b ω h.1 h.2)

end KacFiniteMomentLimitSet
