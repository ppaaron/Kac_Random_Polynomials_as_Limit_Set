import KacLimitSet2611.GaussianSeparatedSmallBall
import KacLimitSet2611.GaussianTwoPointSmallBall
import KacLimitSet2611.GaussianZeroTail

/-! Quantitative Gaussian sampling on one short interval. The grid
size may grow with the requested number of zeros. -/
open Set MeasureTheory
open scoped BigOperators

namespace KacLimitSet2611

noncomputable def gaussianShortCellGrid (a L : ℝ) (m : ℕ) (i : Fin m) : ℝ :=
  a + (L/((m:ℝ)+1))*((i.val:ℝ)+1)

theorem gaussianShortCellGrid_mem {a L : ℝ} (hL : 0≤L) (m : ℕ) (i : Fin m) :
    gaussianShortCellGrid a L m i ∈ Icc a (a+L) := by
  unfold gaussianShortCellGrid
  refine ⟨le_add_of_nonneg_right (by positivity),add_le_add_right ?_ _⟩
  calc
    _ ≤ (L/((m:ℝ)+1))*((m:ℝ)+1) := mul_le_mul_of_nonneg_left
      (add_le_add_left (Nat.cast_le.mpr i.isLt.le) _) (div_nonneg hL (by positivity))
    _ = _ := div_mul_cancel₀ _ (by positivity)

theorem gaussianShortCellGrid_small_measureReal_le (a L : ℝ) (m : ℕ) {ε : ℝ}
    (hL : 0<L) (hL₁ : L≤1) (hε : 0≤ε) :
    gaussianCoefficientMeasure.real {ω | ∀ i : Fin m,
      |gaussianRegularProcess (gaussianShortCellGrid a L m i) ω| ≤ ε} ≤
      ((((Real.exp 2+1)/(2*L))*((m:ℝ)+1))^(m*m))*(2*ε)^m := by
  let d := L/((m:ℝ)+1)
  let c := 2/(Real.exp 2+1)
  have hd : 0<d := div_pos hL (by positivity)
  have hd₁ : d≤1 := (div_le_iff₀ (by positivity : 0<(m:ℝ)+1)).mpr
    (by nlinarith only [hL₁,Nat.cast_nonneg (α := ℝ) m])
  have hc : 0<c := by unfold c; positivity
  have ht : c*d≤Real.tanh d := real_tanh_lower_small hd.le hd₁
  have hun (i j : Fin m) (h : i<j) : d≤gaussianShortCellGrid a L m j-gaussianShortCellGrid a L m i := by
    have hj : (i.val:ℝ)+1≤j.val := by exact_mod_cast Nat.succ_le_of_lt h
    unfold gaussianShortCellGrid
    change d≤(a+d*((j.val:ℝ)+1))-(a+d*((i.val:ℝ)+1))
    have hmul := mul_le_mul_of_nonneg_left hj hd.le
    nlinarith only [hmul]
  have h := gaussianRegularValues_small_box_of_separated (gaussianShortCellGrid a L m) hd hun hε
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by positivity) _))
  have h_inv : (Real.tanh d)⁻¹≤(c*d)⁻¹ := inv_anti₀ (mul_pos hc hd) ht
  rw [←inv_pow]
  have he : (c*d)⁻¹=((Real.exp 2+1)/(2*L))*((m:ℝ)+1) := by
    unfold c d
    have h : Real.exp 2+1 ≠ 0 := by positivity
    field_simp [hL.ne',h]
  rw [← he]
  exact pow_le_pow_left₀ (inv_nonneg.mpr ((mul_pos hc hd).le.trans ht)) h_inv _

theorem exists_gaussianShortCell_count_measureReal_le (L R : ℝ)
    (hL : 0<L) (hL₁ : L≤1) (hR : Real.tanh L<R) (hR₁ : R<1) :
    ∃ C ≥ (0:ℝ), ∀ (A : ℝ), 1≤A → ∀ (a b : ℝ), a≤b → b-a≤L →
      ∀ h m : ℕ,
      gaussianCoefficientMeasure.real {ω | h ≤ gaussianIntervalZeroCount a b ω} ≤
        C*Real.exp (-A) +
        ((((Real.exp 2+1)/(2*L))*((m:ℝ)+1))^(m*m))*
          (2*(A*(∑' j : ℕ, ((j:ℝ)+1)*R^j)*(Real.tanh L/R)^h))^m := by
  obtain ⟨C,hC,hC'⟩ := gaussianCoefficient_envelope_tail
  let M := ∑' j : ℕ, ((j:ℝ)+1)*R^j
  have hr₀ : 0<Real.tanh L := by simpa only [Real.tanh_zero] using real_tanh_strictMono hL
  have hR₀ : 0<R := hr₀.trans hR
  have hM : 0≤M := tsum_nonneg (fun _ => by positivity)
  refine ⟨C,hC,?_⟩
  intro A hA a b hab hbl h m
  let env : Set (ℕ → ℝ) := {ω : ℕ → ℝ | ∃ j : ℕ, A*((j:ℝ)+1) < |ω j|}
  let ε := A*M*(Real.tanh L/R)^h
  let small : Set (ℕ → ℝ) := {ω : ℕ → ℝ | ∀ i : Fin m, |gaussianRegularProcess (gaussianShortCellGrid 0 L m i) ω| ≤ ε}
  let count : Set (ℕ → ℝ) := {ω : ℕ → ℝ | h ≤ gaussianIntervalZeroCount 0 L ω}
  have hsub : count ≤ᵐ[gaussianCoefficientMeasure] (env ∪ small : Set (ℕ → ℝ)) := by
    filter_upwards [gaussianRegularProcess_small_of_many_zeros_ae hL.le hR hR₁] with ω hω hn
    by_cases he : ω∈env
    · exact Or.inl he
    · apply Or.inr
      intro i
      exact hω A h (zero_le_one.trans hA) (fun j => not_lt.mp (fun hj => he ⟨j,hj⟩)) hn
        (gaussianShortCellGrid 0 L m i) (by simpa only [zero_add] using gaussianShortCellGrid_mem (a:=0) hL.le m i)
  have hmeasure : gaussianCoefficientMeasure.real env ≤ C*Real.exp (-A) := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hC' A hA)
    rw [ENNReal.toReal_ofReal (mul_nonneg hC (Real.exp_pos _).le)] at hh
    exact hh
  have hε : 0≤ε := mul_nonneg (mul_nonneg (zero_le_one.trans hA) hM)
    (pow_nonneg (div_nonneg hr₀.le hR₀.le) _)
  have hmain := ((ENNReal.toReal_mono (measure_ne_top gaussianCoefficientMeasure (env∪small))
    (measure_mono_ae hsub)).trans (measureReal_union_le env small)).trans
    (add_le_add hmeasure (gaussianShortCellGrid_small_measureReal_le 0 L m hL hL₁ hε))
  have hshift := gaussianIntervalZeroCount_map_translate (a:=0) (b:=L) hL a
  rw [zero_add,add_comm L a] at hshift
  have hpre : gaussianCoefficientMeasure.real {ω | h ≤ gaussianIntervalZeroCount a (a+L) ω} =
      gaussianCoefficientMeasure.real count := by
    change gaussianCoefficientMeasure.real ((gaussianIntervalZeroCount a (a+L)) ⁻¹' (Ici h)) =
      gaussianCoefficientMeasure.real ((gaussianIntervalZeroCount 0 L) ⁻¹' (Ici h))
    simp only [measureReal_def,
      ←Measure.map_apply (measurable_gaussianIntervalZeroCount a (a+L)) measurableSet_Ici,
      ←Measure.map_apply (measurable_gaussianIntervalZeroCount 0 L) measurableSet_Ici,hshift]
  have hbl' : b ≤ a+L := by linarith only [hbl]
  have hmon : {ω | h ≤ gaussianIntervalZeroCount a b ω} ⊆
      {ω | h ≤ gaussianIntervalZeroCount a (a+L) ω} := by
    intro ω (hω : h ≤ gaussianIntervalZeroCount a b ω)
    exact hω.trans (gaussianIntervalZeroCount_mono le_rfl hbl' ω)
  refine (measureReal_mono hmon).trans ?_
  rw [hpre]
  exact hmain

end KacLimitSet2611

