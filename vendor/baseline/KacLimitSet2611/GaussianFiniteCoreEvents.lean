import KacLimitSet2611.GaussianFiniteCoreGrid
import KacLimitSet2611.GaussianTwoPointSmallBall
import KacLimitSet2611.GaussianShortWindowCount
import KacLimitSet2611.GaussianCoefficientTail
import KacLimitSet2611.ChernoffUpper

/-! Small margins, repeated reference zeros and pairs of very small
values on the core grid together have summable probabilities. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace KacLimitSet2611

def gaussianFiniteCoreSmallNodes (n : ℕ) : Set (ℕ → ℝ) :=
  ⋃ j : Fin (gaussianFiniteCoreMesh n+2), {ω |
    |gaussianRegularProcess (gaussianFiniteCorePoint n j.val) ω|≤(gaussianFiniteCoreStep n)^2}

def gaussianFiniteCoreRepeatedCells (n : ℕ) : Set (ℕ → ℝ) :=
  ⋃ j : Fin (gaussianFiniteCoreMesh n+1), {ω |
    2≤gaussianIntervalZeroCount (gaussianFiniteCorePoint n j.val)
      (gaussianFiniteCorePoint n (j.val+1)) ω}

def gaussianFiniteCoreSmallPairs (n : ℕ) : Set (ℕ → ℝ) :=
  ⋃ j : Fin (gaussianFiniteCoreMesh n+1), {ω |
    |gaussianRegularProcess (gaussianFiniteCorePoint n j.val) ω|≤
      (((n:ℝ)+1)^5+1)*(gaussianFiniteCoreStep n)^2 ∧
    |gaussianRegularProcess (gaussianFiniteCorePoint n (j.val+1)) ω|≤
      (((n:ℝ)+1)^5+1)*(gaussianFiniteCoreStep n)^2}

def gaussianFiniteCoreBad (n : ℕ) : Set (ℕ → ℝ) :=
  (gaussianFiniteCoreSmallNodes n ∪ gaussianFiniteCoreRepeatedCells n) ∪ gaussianFiniteCoreSmallPairs n

theorem measurableSet_gaussianFiniteCoreBad (n : ℕ) : MeasurableSet (gaussianFiniteCoreBad n) := by
  unfold gaussianFiniteCoreBad gaussianFiniteCoreSmallNodes gaussianFiniteCoreRepeatedCells gaussianFiniteCoreSmallPairs
  exact ((MeasurableSet.iUnion (fun _ => measurableSet_le (measurable_gaussianRegularProcess _).abs measurable_const)).union
    (MeasurableSet.iUnion (fun _ => measurableSet_le measurable_const
      (measurable_gaussianIntervalZeroCount _ _)))).union
    (MeasurableSet.iUnion (fun _ => (measurableSet_le (measurable_gaussianRegularProcess _).abs measurable_const).inter
      (measurableSet_le (measurable_gaussianRegularProcess _).abs measurable_const)))

theorem summable_gaussianFiniteCoreBad :
    Summable (fun n => gaussianCoefficientMeasure.real (gaussianFiniteCoreBad n)) := by
  obtain ⟨C,hC,hcell⟩ := exists_gaussianIntervalZeroCount_two_bound
  obtain ⟨D,hD,hpair⟩ := exists_gaussianRegularProcess_pair_smallBall_real_le
  let c := 2*(Real.sqrt (2*Real.pi))⁻¹
  let A := 2*c+C+4*D
  have hc : 0≤c := by dsimp only [c]; positivity
  have hs : Summable (fun n : ℕ => A*(((n:ℝ)+1)^2)⁻¹) := by
    apply Summable.mul_left
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ)< -1))
    have he (n : ℕ) : ((n:ℝ)+1)^(-2:ℝ)=(((n:ℝ)+1)^2)⁻¹ := by
      rw [show (-2:ℝ)= -(2:ℝ) by ring,Real.rpow_neg (by positivity),Real.rpow_two]
    simpa only [Nat.cast_add,Nat.cast_one,he] using h
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [eventual_gaussianFiniteCoreStep_bounds,eventually_gaussianFiniteCoreLength_bounds,
    eventually_ge_atTop (1:ℕ)] with n hδ hL hn
  rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  dsimp only at hδ
  let N := (n:ℝ)+1
  let L := 2*gaussianFiniteCoreEndpoint n
  let m := gaussianFiniteCoreMesh n
  let δ := gaussianFiniteCoreStep n
  let F (j : ℕ) := gaussianRegularProcess (gaussianFiniteCorePoint n j)
  have hN₀ : 0<N := by dsimp only [N]; positivity
  have hN₁ : 1≤N := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hL' : L≤N := hL.2.trans (by
    have hpos : (0:ℝ)<n := Nat.cast_pos.mpr (zero_lt_one.trans_le hn)
    have h := Real.log_le_sub_one_of_pos hpos
    dsimp only [N]
    linarith)
  have hδ₀ : 0<δ := hδ.1
  have hδ₁ : δ≤1 := hδ.2.1.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hN₁))
  have hx (j : ℕ) : gaussianFiniteCorePoint n (j+1)-gaussianFiniteCorePoint n j=δ :=
    gaussianGridPoint_succ_sub _ _ _ _
  have hxlt (j : ℕ) : gaussianFiniteCorePoint n j<gaussianFiniteCorePoint n (j+1) :=
    sub_pos.mp (by rw [hx]; exact hδ₀)
  have hlen : ((m:ℝ)+1)*δ=L := by rw [mul_comm]; exact gaussianFiniteCoreStep_mul_cells n
  have hnode : gaussianCoefficientMeasure.real (gaussianFiniteCoreSmallNodes n) ≤ 2*c*(L*δ) := by
    unfold gaussianFiniteCoreSmallNodes
    apply (measureReal_iUnion_fintype_le _).trans
    have hprob (j : Fin (m+2)) : gaussianCoefficientMeasure.real {ω | |F j.val ω|≤δ^2}≤c*δ^2 := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (gaussianRegularProcess_smallBall (gaussianFiniteCorePoint n j.val) (δ^2) (sq_nonneg _))
      rw [ENNReal.toReal_ofReal (mul_nonneg hc (sq_nonneg _))] at h
      exact h
    calc
      _ ≤ ∑ _ : Fin (m+2), c*δ^2 := Finset.sum_le_sum (fun j _ => hprob j)
      _ = ((m:ℝ)+2)*(c*δ^2) := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
      _ ≤ (2*((m:ℝ)+1))*(c*δ^2) := mul_le_mul_of_nonneg_right
        (by linarith [Nat.cast_nonneg (α := ℝ) m]) (mul_nonneg hc (sq_nonneg _))
      _ = _ := by rw [←hlen]; ring
  have hrep : gaussianCoefficientMeasure.real (gaussianFiniteCoreRepeatedCells n) ≤ C*(L*δ) := by
    unfold gaussianFiniteCoreRepeatedCells
    apply (measureReal_iUnion_fintype_le _).trans
    calc
      _ ≤ ∑ _ : Fin (m+1), C*δ^2 := Finset.sum_le_sum (fun j _ => by
        have h := hcell _ _ (hxlt j.val)
        rwa [hx] at h)
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
        rw [←hlen]
        ring
  have hpair' : gaussianCoefficientMeasure.real (gaussianFiniteCoreSmallPairs n) ≤
      D*(N^5+1)^2*(L*δ^2) := by
    unfold gaussianFiniteCoreSmallPairs
    apply (measureReal_iUnion_fintype_le _).trans
    calc
      _ ≤ ∑ _ : Fin (m+1), D*((N^5+1)*δ^2)^2/δ := Finset.sum_le_sum (fun j _ => by
        have h := hpair _ _ ((N^5+1)*δ^2) (hxlt j.val)
          (by rw [hx]; exact hδ₁) (by positivity)
        rwa [hx] at h)
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
        rw [←hlen]
        field_simp [hδ₀.ne']
  have h14 : L*δ≤(N^2)⁻¹ := by
    calc
      _ ≤ N*(N^15)⁻¹ := mul_le_mul hL' hδ.2.1 hδ₀.le hN₀.le
      _ = (N^14)⁻¹ := by field_simp [hN₀.ne']
      _ ≤ _ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hN₁ (by norm_num))
  have h19 : (N^5+1)^2*(L*δ^2)≤4*(N^2)⁻¹ := by
    have hh : N^5+1≤2*N^5 := by linarith [one_le_pow₀ hN₁ (n := 5)]
    calc
      _ ≤ (2*N^5)^2*(N*((N^15)⁻¹)^2) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hh 2)
          (mul_le_mul hL' (pow_le_pow_left₀ hδ₀.le hδ.2.1 2) (sq_nonneg _) hN₀.le)
          (mul_nonneg (zero_le_one.trans hL.1) (sq_nonneg _)) (sq_nonneg _)
      _ = 4*(N^19)⁻¹ := by field_simp [hN₀.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
        (pow_le_pow_right₀ hN₁ (by norm_num))) (by norm_num)
  have hpair'' : gaussianCoefficientMeasure.real (gaussianFiniteCoreSmallPairs n)≤4*D*(N^2)⁻¹ := by
    exact hpair'.trans (by
      have h := mul_le_mul_of_nonneg_left h19 hD
      linarith only [h])
  unfold gaussianFiniteCoreBad
  calc
    _ ≤ (gaussianCoefficientMeasure.real (gaussianFiniteCoreSmallNodes n)+
        gaussianCoefficientMeasure.real (gaussianFiniteCoreRepeatedCells n))+
          gaussianCoefficientMeasure.real (gaussianFiniteCoreSmallPairs n) :=
      (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    _ ≤ (2*c*(N^2)⁻¹+C*(N^2)⁻¹)+4*D*(N^2)⁻¹ :=
      add_le_add (add_le_add (hnode.trans (mul_le_mul_of_nonneg_left h14 (by positivity)))
        (hrep.trans (mul_le_mul_of_nonneg_left h14 hC))) hpair''
    _ = _ := by unfold A; ring

def gaussianFiniteCoefficientEnvelopeBad (n : ℕ) : Set (ℕ → ℝ) :=
  {ω | ∃ j : ℕ, ((n:ℝ)+1)*((j:ℝ)+1) < |ω j|}

theorem measurableSet_gaussianFiniteCoefficientEnvelopeBad (n : ℕ) :
    MeasurableSet (gaussianFiniteCoefficientEnvelopeBad n) := by
  rw [show gaussianFiniteCoefficientEnvelopeBad n =
    ⋃ j : ℕ, {ω | ((n:ℝ)+1)*((j:ℝ)+1) < |ω j|} by
      ext ω
      simp [gaussianFiniteCoefficientEnvelopeBad]]
  exact MeasurableSet.iUnion (fun j => measurableSet_lt measurable_const (measurable_pi_apply j).abs)

theorem summable_gaussianFiniteCoefficientEnvelopeBad :
    Summable (fun n => gaussianCoefficientMeasure.real (gaussianFiniteCoefficientEnvelopeBad n)) := by
  obtain ⟨C,hC,hbound⟩ := gaussianCoefficient_envelope_tail
  have hs : Summable (fun n : ℕ => C*Real.exp (-((n:ℝ)+1))) := by
    have h := (summable_geometric_of_lt_one (Real.exp_pos (-1)).le (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left
      (C*Real.exp (-1))
    convert h using 1
    funext n
    rw [←Real.exp_nat_mul, mul_assoc,←Real.exp_add]
    congr 2
    ring
  apply hs.of_nonneg_of_le (fun _ => measureReal_nonneg)
  intro n
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (hbound ((n:ℝ)+1) (le_add_of_nonneg_left (Nat.cast_nonneg n)))
  rw [ENNReal.toReal_ofReal (mul_nonneg hC (Real.exp_pos _).le)] at h
  exact h

end KacLimitSet2611
