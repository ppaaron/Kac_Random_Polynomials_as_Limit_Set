import KacLimitSet2611.GaussianRestartError
import KacLimitSet2611.GaussianZeroCountCoupling

/-! Comparing zero counts at their old and independently restarted coefficients. -/
open MeasureTheory Set
open scoped BigOperators

namespace KacLimitSet2611

theorem exists_gaussianDegreeRestart_count_mesh_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (h : ℕ) {a b : ℝ}, a < b →
      ∀ (m : ℕ) (ε r : ℝ), 0 < ε →
      (∀ t ∈ Icc a b, |Real.tanh t| ≤ r) →
      (gaussianProductMeasure (ℤ ⊕ ℕ)).real {ω |
        gaussianDegreeIntervalZeroCount (n+(h:ℤ)) a b (reindexCoefficients Sum.inl ω) ≠
          gaussianIntervalZeroCount a b (reindexCoefficients (degreeRestartIndex n h) ω)} ≤
        4*((m:ℝ)+2)*(r^h)^2/ε^2 +
          ((m:ℝ)+2)*((2*(Real.sqrt (2*Real.pi))⁻¹)*ε) +
          2*C*(b-a)^2/((m:ℝ)+1) := by
  obtain ⟨C,hC,hCouple⟩ := exists_gaussianZeroCount_coupling_bound
  refine ⟨C,hC,?_⟩
  intro n h a b hab m ε r hε hr
  let Ω := (ℤ ⊕ ℕ) → ℝ
  let μ := gaussianProductMeasure (ℤ ⊕ ℕ)
  let f := reindexCoefficients (degreePastIndex (n+(h:ℤ)))
  let g := reindexCoefficients (degreeRestartIndex n h)
  have hf : MeasurePreserving f μ gaussianCoefficientMeasure :=
    ⟨measurable_reindexCoefficients _,gaussianProductMeasure_map_reindex _
      (degreePastIndex_injective _)⟩
  have hg : MeasurePreserving g μ gaussianCoefficientMeasure :=
    ⟨measurable_reindexCoefficients _,gaussianProductMeasure_map_reindex _
      (degreeRestartIndex_injective n h)⟩
  let x := gaussianGridPoint a b m
  let A (j : Fin (m+2)) : Set Ω := {ω | ε <
    |gaussianRegularProcess (x j) (f ω)-gaussianRegularProcess (x j) (g ω)|}
  have hx (j : Fin (m+2)) : x j ∈ Icc a b := by
    have hm := gaussianGridPoint_mono hab.le m
    refine ⟨?_,?_⟩
    · simpa only [x,gaussianGridPoint_zero] using hm (Nat.zero_le j.val)
    · simpa only [x,gaussianGridPoint_last] using hm (show j.val ≤ m+1 by
        have hj := j.isLt
        omega)
  have hA (j : Fin (m+2)) : μ.real (A j) ≤ 4*(r^h)^2/ε^2 :=
    gaussianDegreeRestart_value_error_bound n h _ ε r hε (hr _ (hx j))
  have hobs : μ.real (⋃ j,A j) ≤ 4*((m:ℝ)+2)*(r^h)^2/ε^2 := by
    calc
      _ ≤ ∑ j, μ.real (A j) := measureReal_iUnion_fintype_le A
      _ ≤ ∑ _ : Fin (m+2), (4*(r^h)^2/ε^2) := Finset.sum_le_sum (fun j _ => hA j)
      _ = _ := by simp; ring
  have hU : {ω | ∃ j : Fin (m+2), ε <
      |gaussianRegularProcess (gaussianGridPoint a b m j) (f ω) -
        gaussianRegularProcess (gaussianGridPoint a b m j) (g ω)|} = ⋃ j,A j := by
    ext ω
    rw [mem_iUnion]
    rfl
  have hmain := hCouple μ f g hf hg hab m ε hε.le
  rw [hU] at hmain
  refine hmain.trans ?_
  have hl : 2*((m:ℝ)+1)*(C*(gaussianGridStep a b m)^2) = 2*C*(b-a)^2/((m:ℝ)+1) := by
    rw [gaussianGridStep]
    field_simp
  rw [hl]
  exact add_le_add (add_le_add hobs le_rfl) le_rfl

theorem exists_gaussianDegreeRestart_count_exp_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (h : ℕ) {a b : ℝ}, a < b →
      ∀ T : ℝ, (∀ t ∈ Icc a b, |t| ≤ T) →
      (gaussianProductMeasure (ℤ ⊕ ℕ)).real {ω |
        gaussianDegreeIntervalZeroCount (n+(h:ℤ)) a b (reindexCoefficients Sum.inl ω) ≠
          gaussianIntervalZeroCount a b (reindexCoefficients (degreeRestartIndex n h) ω)} ≤
        C*(1+(b-a)^2)*Real.exp (-(h:ℝ)*Real.exp (-2*T)/3) := by
  obtain ⟨D,hD,hmul⟩ := exists_gaussianDegreeRestart_count_mesh_bound
  let c := 2*(Real.sqrt (2*Real.pi))⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨16+4*c+2*D,by positivity,?_⟩
  intro n h a b hab T hT
  let v := Real.exp (-2*T)
  let k := (h:ℝ)*v/3
  let s := Real.exp k
  let m := ⌈s⌉₊
  let ε := (s^2)⁻¹
  have hT0 : 0 ≤ T := (abs_nonneg _).trans (hT a ⟨le_rfl,hab.le⟩)
  have hv0 : 0 ≤ v := (Real.exp_pos _).le
  have hv1 : v ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hk0 : 0 ≤ k := by dsimp [k]; positivity
  have hs : 0 < s := Real.exp_pos _
  have hs1 : 1 ≤ s := Real.one_le_exp hk0
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hms : s ≤ (m:ℝ)+1 := (Nat.le_ceil s).trans (by linarith)
  have hmS : (m:ℝ)+2 ≤ 4*s := by linarith [Nat.ceil_lt_add_one hs.le]
  have hp : (1-v)^h ≤ (s^3)⁻¹ := by
    calc
      _ ≤ (Real.exp (-v))^h := pow_le_pow_left₀ (sub_nonneg.mpr hv1)
        (by linarith [Real.add_one_le_exp (-v)]) h
      _ = _ := by
        rw [← Real.exp_nat_mul, show (h:ℝ)*(-v) = -((↑(3:ℕ):ℝ)*k) by
          dsimp only [k]; norm_num; ring, Real.exp_neg, Real.exp_nat_mul]
  have hmain := hmul n h hab m ε (1-v) hε
    (fun t ht => abs_tanh_le_one_sub_exp (hT t ht))
  have h₁ : 4*((m:ℝ)+2)*((1-v)^h)^2/ε^2 ≤ 16/s := by
    calc
      _ ≤ 4*((m:ℝ)+2)*((s^3)⁻¹)^2/ε^2 := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hv1) _) hp 2) (by positivity)) (by positivity)
      _ = 4*((m:ℝ)+2)/s^2 := by
        dsimp only [ε]
        field_simp [hs.ne']
      _ ≤ 4*(4*s)/s^2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmS (by norm_num)) (sq_nonneg _)
      _ = _ := by field_simp [hs.ne']; ring
  have h₂ : ((m:ℝ)+2)*(c*ε) ≤ 4*c/s := by
    calc
      _ ≤ 4*s*(c*ε) := mul_le_mul_of_nonneg_right hmS (mul_nonneg hc hε.le)
      _ = _ := by dsimp only [ε]; field_simp [hs.ne']
  have h₃ : 2*D*(b-a)^2/((m:ℝ)+1) ≤ 2*D*(b-a)^2/s :=
    div_le_div_of_nonneg_left (by positivity) hs hms
  refine hmain.trans ((add_le_add (add_le_add h₁ h₂) h₃).trans ?_)
  have hex : Real.exp (-(h:ℝ)*Real.exp (-2*T)/3) = s⁻¹ := by
    rw [show -(h:ℝ)*Real.exp (-2*T)/3 = -k by dsimp only [k,v]; ring, Real.exp_neg]
  rw [hex]
  have hls : 0 ≤ (b-a)^2 := sq_nonneg _
  have hnum : 16+4*c+2*D*(b-a)^2 ≤ (16+4*c+2*D)*(1+(b-a)^2) := by
    nlinarith [mul_nonneg hc hls]
  simpa only [div_eq_mul_inv,add_mul] using mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hs.le)

end KacLimitSet2611
