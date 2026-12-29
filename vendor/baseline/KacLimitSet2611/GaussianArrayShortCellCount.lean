import KacLimitSet2611.GaussianShortCellStretchedTail
import KacLimitSet2611.GaussianDegreeProcess

/-! A probability-one event controls every short cell across all rows.
The counting argument uses the individual row laws. -/
open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace KacLimitSet2611

theorem ae_gaussian_rows_avoid_small_cells
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (g : ℕ → Ω → ℕ → ℝ) (hg : ∀ n, MeasurePreserving (g n) μ gaussianCoefficientMeasure)
    (M : ℕ → ℕ) (hM : ∀ᶠ n : ℕ in atTop, M n≤n+1)
    (F : (n : ℕ) → Fin (M n) → Set (ℕ → ℝ)) (hF : ∀ n j, MeasurableSet (F n j))
    {B : ℝ} (hB : 0≤B)
    (hbound : ∀ᶠ n : ℕ in atTop, ∀ j, gaussianCoefficientMeasure.real (F n j) ≤
      B*((((n:ℝ)+1)^3)⁻¹)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ j : Fin (M n), g n ω∉F n j := by
  let E (n : ℕ) : Set Ω := ⋃ j, g n ⁻¹' F n j
  have hsum : Summable (fun n => μ.real (E n)) := by
    have hs : Summable (fun n : ℕ => (((n:ℝ)+1)^2)⁻¹) := by
      have h := (summable_nat_add_iff 1).mpr
        (Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ) < -1))
      have he (n : ℕ) : ((n:ℝ)+1)^(-2:ℝ) = (((n:ℝ)+1)^2)⁻¹ := by
        rw [show (-2:ℝ) = -(2:ℝ) by rfl,Real.rpow_neg (by positivity),Real.rpow_two]
      simpa only [Nat.cast_add,Nat.cast_one,he] using h
    apply (hs.mul_left B).of_norm_bounded_eventually_nat
    filter_upwards [hM,hbound] with n hn hcount
    let N := (n:ℝ)+1
    have hN : 0<N := by unfold N; positivity
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    change μ.real (E n)≤B*(N^2)⁻¹
    calc
      _ ≤ ∑ j : Fin (M n), μ.real (g n ⁻¹' F n j) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Fin (M n), B*(N^3)⁻¹ := by
        apply Finset.sum_le_sum
        intro j _
        rw [(hg n).measureReal_preimage (hF n j).nullMeasurableSet]
        exact hcount j
      _ = ((M n:ℕ):ℝ)*(B*(N^3)⁻¹) := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      _ ≤ N*(B*(N^3)⁻¹) := mul_le_mul_of_nonneg_right (by
        have hc' : ((M n:ℕ):ℝ)≤((n+1:ℕ):ℝ) := Nat.cast_le.mpr hn
        simpa only [N,Nat.cast_add,Nat.cast_one] using hc') (by positivity)
      _ = _ := by field_simp [hN.ne']
  filter_upwards [ae_eventually_notMem_of_summable_measureReal hsum] with ω hω
  filter_upwards [hω] with n hn j
  exact fun h => hn (mem_iUnion.mpr ⟨j,h⟩)

theorem ae_gaussian_row_shortCell_zeroCounts_lt_threshold
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (g : ℕ → Ω → ℕ → ℝ) (hg : ∀ n, MeasurePreserving (g n) μ gaussianCoefficientMeasure)
    (M : ℕ → ℕ) (hM : ∀ᶠ n : ℕ in atTop, M n≤n+1)
    (a b : (n : ℕ) → Fin (M n) → ℝ) {L : ℝ} (hL : 0<L) (hL₁ : L≤1)
    (hgeom : ∀ᶠ n : ℕ in atTop, ∀ j, a n j≤b n j ∧ b n j-a n j≤L) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ j : Fin (M n),
      gaussianIntervalZeroCount (a n j) (b n j) (g n ω) < gaussianMainCellRootThreshold n := by
  obtain ⟨B,hB,c,hc,h⟩ := exists_gaussian_shortCell_stretched_count_tail L hL hL₁
  let F (n : ℕ) (j : Fin (M n)) := {ξ : ℕ → ℝ |
    gaussianMainCellRootThreshold n≤gaussianIntervalZeroCount (a n j) (b n j) ξ}
  have hF (n : ℕ) (j : Fin (M n)) : MeasurableSet (F n j) :=
    measurableSet_le measurable_const (measurable_gaussianIntervalZeroCount _ _)
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ j, gaussianCoefficientMeasure.real (F n j)≤
      B*((((n:ℝ)+1)^3)⁻¹) := by
    filter_upwards [hgeom,tendsto_gaussianMainCellRootThreshold_atTop.eventually h,
      eventually_exp_neg_gaussianMainCellRootThreshold_le_inv_power hc 3] with n hn hcount hexp j
    exact (hcount (a n j) (b n j) (hn j).1 (hn j).2).trans (mul_le_mul_of_nonneg_left hexp hB.le)
  exact (ae_gaussian_rows_avoid_small_cells g hg M hM F hF hB.le hbound).mono
    (fun _ h => h.mono (fun _ h' j => lt_of_not_ge (h' j)))

theorem ae_gaussian_row_shortCell_exists_large_sample
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (g : ℕ → Ω → ℕ → ℝ) (hg : ∀ n, MeasurePreserving (g n) μ gaussianCoefficientMeasure)
    (M : ℕ → ℕ) (hM : ∀ᶠ n : ℕ in atTop, M n≤n+1)
    (a b : (n : ℕ) → Fin (M n) → ℝ) {L W q : ℝ}
    (hL : 0<L) (hW : 0<W) (hq : 0<q) (hq₁ : q<1)
    (hgeom : ∀ᶠ n : ℕ in atTop, ∀ j, L≤b n j-a n j ∧ b n j-a n j≤1) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ j : Fin (M n),
      let h := gaussianMainCellRootThreshold n
      let m := gaussianCellSampleCount h
      ∃ i : Fin m, W*(h:ℝ)^2*q^h <
        |gaussianRegularProcess (gaussianShortCellGrid (a n j) (b n j-a n j) m i) (g n ω)| := by
  let C := max 1 ((Real.exp 2+1)/(2*L))
  let D := 2*W
  let c := (-Real.log q)/4
  have hC : 1≤C := le_max_left _ _
  have hD : 0<D := mul_pos (by norm_num) hW
  have hc : 0<c := div_pos (neg_pos.mpr (Real.log_neg hq hq₁)) (by norm_num)
  let h (n : ℕ) := gaussianMainCellRootThreshold n
  let m (n : ℕ) := gaussianCellSampleCount (h n)
  let δ (n : ℕ) := W*(h n:ℝ)^2*q^(h n)
  let F (n : ℕ) (j : Fin (M n)) : Set (ℕ → ℝ) := {ξ |
    ∀ i : Fin (m n), |gaussianRegularProcess (gaussianShortCellGrid (a n j) (b n j-a n j) (m n) i) ξ|≤δ n}
  have hF (n : ℕ) (j : Fin (M n)) : MeasurableSet (F n j) := by
    rw [show F n j = ⋂ i : Fin (m n), {ξ : ℕ → ℝ |
      |gaussianRegularProcess (gaussianShortCellGrid (a n j) (b n j-a n j) (m n) i) ξ|≤δ n} by
        ext ξ
        simp only [F,Set.mem_setOf_eq,Set.mem_iInter]]
    exact MeasurableSet.iInter (fun i => measurableSet_le
      (measurable_gaussianRegularProcess (gaussianShortCellGrid (a n j) (b n j-a n j) (m n) i)).abs
      measurable_const)
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ j, gaussianCoefficientMeasure.real (F n j)≤
      1*((((n:ℝ)+1)^3)⁻¹) := by
    filter_upwards [hgeom,tendsto_gaussianMainCellRootThreshold_atTop.eventually
        (eventually_gaussian_sampleFactor_le_stretched_exp hC hD hq hq₁),
      eventually_exp_neg_gaussianMainCellRootThreshold_le_inv_power hc 3] with n hn hsmall hrate j
    let l := b n j-a n j
    have hl : 0<l := hL.trans_le (hn j).1
    have hh : 0≤δ n := mul_nonneg (mul_nonneg hW.le (sq_nonneg _)) (pow_nonneg hq.le _)
    have hcoef : ((Real.exp 2+1)/(2*l)) ≤ C :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by
        exact mul_le_mul_of_nonneg_left (hn j).1 (by norm_num))).trans (le_max_right _ _)
    have hk := gaussianShortCellGrid_small_measureReal_le (a n j) l (m n) hl (hn j).2 hh
    have hparam : 2*δ n = D*(h n:ℝ)^2*q^(h n) := by unfold δ D; ring
    have hs : (C*((m n:ℝ)+1))^((m n)*(m n))*(D*(h n:ℝ)^2*q^(h n))^(m n) ≤
        Real.exp (-c*((h n:ℝ)*Real.sqrt (h n:ℝ))) := hsmall
    calc
      _ ≤ (((Real.exp 2+1)/(2*l))*((m n:ℝ)+1))^((m n)*(m n))*(2*δ n)^(m n) := hk
      _ ≤ (C*((m n:ℝ)+1))^((m n)*(m n))*(D*(h n:ℝ)^2*q^(h n))^(m n) := by
        rw [←hparam]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (mul_nonneg (by norm_num) hh) _)
        apply pow_le_pow_left₀ (by positivity)
        exact mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ ≤ _ := (hs.trans hrate).trans_eq (one_mul _).symm
  filter_upwards [ae_gaussian_rows_avoid_small_cells g hg M hM F hF zero_le_one hbound] with ω hω
  filter_upwards [hω] with n hn j
  dsimp only
  by_contra! hbad
  exact hn j hbad

end KacLimitSet2611

