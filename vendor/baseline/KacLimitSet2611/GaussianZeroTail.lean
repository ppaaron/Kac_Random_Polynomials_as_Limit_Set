import KacLimitSet2611.GaussianCoefficientTail
import KacLimitSet2611.GaussianJointSmallBall
import KacLimitSet2611.GaussianManyZerosBound

/-! On each fixed compact interval the Gaussian zero-count tail admits
every exponential rate. The multiplicative constant may depend on the interval
and the rate. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace KacLimitSet2611

private theorem distinct_sites_in_interval {L : ℝ} (hL : 0 < L) (k : ℕ) :
    ∃ s : List ℝ, s.Nodup ∧ s.length = k ∧ ∀ u ∈ s, u ∈ Icc 0 L := by
  let δ := L / ((k : ℝ)+1)
  have hδ : 0 < δ := div_pos hL (by positivity)
  let u : Fin k → ℝ := fun i => δ * i.val
  have hu : Function.Injective u := by
    intro i j hij
    apply Fin.ext
    have h : (i.val : ℝ) = (j.val : ℝ) := mul_left_cancel₀ hδ.ne' hij
    exact_mod_cast h
  refine ⟨List.ofFn u, List.nodup_ofFn.mpr hu, List.length_ofFn, ?_⟩
  intro v hv
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hv
  refine ⟨mul_nonneg hδ.le (Nat.cast_nonneg _), ?_⟩
  calc
    u i ≤ δ * ((k : ℝ)+1) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ_of_le i.isLt.le) hδ.le
    _ = L := div_mul_cancel₀ _ (by positivity)

private theorem gaussianIntervalZeroCount_exponential_tail_pos {L b : ℝ}
    (hL : 0 < L) (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      gaussianCoefficientMeasure {ω | n ≤ gaussianIntervalZeroCount 0 L ω} ≤
        ENNReal.ofReal (C * Real.exp (-b * (n : ℝ))) := by
  let r := Real.tanh L
  have hr : 0 < r := by simpa only [Real.tanh_zero] using real_tanh_strictMono hL
  have hr1 : r < 1 := Real.tanh_lt_one L
  let R := (1+r)/2
  have hrR : r < R := by dsimp [R]; linarith
  have hR : 0 < R := hr.trans hrR
  have hR1 : R < 1 := by dsimp [R]; linarith
  let q := r/R
  have hq : 0 < q := div_pos hr hR
  have hq1 : q < 1 := (div_lt_one hR).mpr hrR
  let c := (1+q)/2
  have hc : 0 < c := by dsimp [c]; linarith
  have hqc : q < c := by dsimp [c]; linarith
  have hc1 : c < 1 := by dsimp [c]; linarith
  let d := q/c
  have hd : 0 ≤ d := div_nonneg hq.le hc.le
  have hd1 : d < 1 := (div_lt_one hc).mpr hqc
  have hdc : d*c = q := div_mul_cancel₀ q hc.ne'
  obtain ⟨k, hk⟩ := ((tendsto_order.mp (tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc1)).2
    _ (Real.exp_pos (-b))).exists
  obtain ⟨s, hs, hsk, hLs⟩ := distinct_sites_in_interval hL k
  obtain ⟨C₁, hC₁, henv⟩ := gaussianCoefficient_envelope_tail
  obtain ⟨C₂, hC₂, hbox⟩ := gaussianRegularProcess_joint_smallBall s hs
  let M := ∑' j : ℕ, ((j : ℝ)+1)*R^j
  let W := ∑' j : ℕ, ((j : ℝ)+1)*d^j
  have hM : 0 ≤ M := tsum_nonneg (fun _ => by positivity)
  have hW : 0 ≤ W := tsum_nonneg (fun _ => by positivity)
  let D := ((b+1)*M)*W
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨C₁+C₂*D^k, by positivity, fun n => ?_⟩
  let T := (b+1)*((n : ℝ)+1)
  have hT : 1 ≤ T := by
    dsimp [T]
    nlinarith [mul_nonneg hb.le (Nat.cast_nonneg (α := ℝ) n)]
  have hw : ((n : ℝ)+1)*d^n ≤ W :=
    (summable_nat_add_one_mul_geometric hd hd1).le_tsum n (fun _ _ => by positivity)
  have hsmall : T * M * q^n ≤ D*c^n := by
    calc
      _ = (((b+1)*M) * (((n : ℝ)+1)*d^n)) * c^n := by
        dsimp only [T]
        rw [← hdc, mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw (by positivity)) (pow_nonneg hc.le _)
  let bad := {ω : ℕ → ℝ | ∃ j : ℕ, T * ((j : ℝ)+1) < |ω j|}
  let small := {ω : ℕ → ℝ | ∀ u ∈ s, |gaussianRegularProcess u ω| ≤ D*c^n}
  have hcover : {ω | n ≤ gaussianIntervalZeroCount 0 L ω} ≤ᵐ[gaussianCoefficientMeasure]
      (bad ∪ small : Set (ℕ → ℝ)) := by
    filter_upwards [gaussianRegularProcess_small_of_many_zeros_ae hL.le hrR hR1] with ω hω hn
    by_cases h : ω ∈ bad
    · exact Or.inl h
    · have hen (j : ℕ) : |ω j| ≤ T*((j : ℝ)+1) := le_of_not_gt (fun hj => h ⟨j, hj⟩)
      exact Or.inr (fun u hu => (hω T n (zero_le_one.trans hT) hen hn u (hLs u hu)).trans hsmall)
  have hbad : gaussianCoefficientMeasure bad ≤ ENNReal.ofReal (C₁ * Real.exp (-b*(n : ℝ))) := by
    apply (henv T hT).trans
    apply ENNReal.ofReal_le_ofReal
    gcongr
    dsimp [T]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hsmallMeasure : gaussianCoefficientMeasure small ≤
      ENNReal.ofReal ((C₂*D^k) * Real.exp (-b*(n : ℝ))) := by
    apply (hbox (D*c^n) (by positivity)).trans
    apply ENNReal.ofReal_le_ofReal
    calc
      C₂ * (D*c^n)^s.length = (C₂ * D^k) * (c^k)^n := by
        rw [hsk, mul_pow, ← pow_mul, Nat.mul_comm n k, pow_mul]
        ring
      _ ≤ (C₂ * D^k) * (Real.exp (-b))^n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk.le n) (by positivity)
      _ = _ := by rw [← Real.exp_nat_mul, mul_comm (n : ℝ)]
  calc
    _ ≤ gaussianCoefficientMeasure (bad ∪ small) := measure_mono_ae hcover
    _ ≤ gaussianCoefficientMeasure bad + gaussianCoefficientMeasure small := measure_union_le _ _
    _ ≤ ENNReal.ofReal (C₁ * Real.exp (-b*(n : ℝ))) +
        ENNReal.ofReal ((C₂*D^k) * Real.exp (-b*(n : ℝ))) := add_le_add hbad hsmallMeasure
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]

theorem gaussianIntervalZeroCount_exponential_tail (L b : ℝ) (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, gaussianCoefficientMeasure
      {ω | n ≤ gaussianIntervalZeroCount 0 L ω} ≤
        ENNReal.ofReal (C * Real.exp (-b*(n : ℝ))) := by
  have hpos : 0 < max L 1 := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨C, hC, htail⟩ := gaussianIntervalZeroCount_exponential_tail_pos hpos hb
  exact ⟨C, hC, fun n => (measure_mono (fun ω (hω : n ≤ gaussianIntervalZeroCount 0 L ω) =>
    hω.trans (gaussianIntervalZeroCount_mono le_rfl (le_max_left L 1) ω))).trans (htail n)⟩

end KacLimitSet2611
