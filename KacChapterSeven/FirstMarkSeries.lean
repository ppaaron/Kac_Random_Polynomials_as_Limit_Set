import KacChapterSeven.InwardSignLower

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem sixty_exp : 60 ≤ Real.exp 4.1 := by
  rw [show (4.1:ℝ) = (4:ℕ)*1 + 0.1 by norm_num,Real.exp_add,Real.exp_nat_mul]
  apply le_trans _ (mul_le_mul
    (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4)
    (Real.add_one_le_exp 0.1) (by norm_num) (by positivity))
  norm_num

theorem sixty_spacing {m b : Path} {L : ℝ} (h : InwardParameters L m b)
    (hL : 30 ≤ L) (i : ℕ) : 60*m i ≤ m (i+1) := by
  let k := clusterIndex i
  let j := i-firstLayer k
  obtain ⟨ha,hb⟩ := cluster_bounds i
  rw [firstLayer] at hb
  have he : firstLayer k + j = i := Nat.add_sub_of_le ha
  have hj : j ≤ k+1 := by unfold j k; omega
  have hmi : 0 ≤ m i := zero_le_two.trans (all_scales h (by linarith) _)
  rcases eq_or_lt_of_le hj with e|e
  · have ht := (h.2 k).2.1
    rw [← e,he] at ht
    rw [ht,mul_comm 60]
    apply mul_le_mul_of_nonneg_left _ hmi
    linarith only [Real.add_one_le_exp (4*L*((k:ℝ)+1)),hL,mul_nonneg (show 0 ≤ L by linarith)
      (Nat.cast_nonneg (α := ℝ) k)]
  · have ht := (h.2 k).1 (j+1) e
    rw [← add_assoc,he,Nat.cast_add,Nat.cast_one,mul_add,mul_one,Real.exp_add,← mul_assoc,
      ← (h.2 k).1 j hj,he] at ht
    rw [ht,mul_comm 60]
    exact mul_le_mul_of_nonneg_left (sixty_exp) hmi
theorem mark_scale_later {L : ℝ} {m b : Path} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (i j : ℕ) : m i * 60^j ≤ m (i+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,← mul_assoc,mul_comm _ 60,← add_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (sixty_spacing hp hL _)

theorem mark_minimum {L : ℝ} {m b : Path} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (i : ℕ) : 60 ≤ m i := by
  have h := mark_scale_later hp hL 0 i
  rw [zero_add,hp.1] at h
  exact sixty_exp.trans ((le_mul_of_one_le_right (Real.exp_pos _).le
    (one_le_pow₀ (by norm_num))).trans h)

theorem hit_mass_real {a : ℝ} (ha : 2 ≤ a) (j : ℕ) :
    (markColumn a).real (firstHit j) = 1/a * (1-1/a)^j := by
  have h : 0 < a := by linarith
  have hh : 0 ≤ 1-1/a := sub_nonneg.mpr ((div_le_one h).mpr (by linarith))
  rw [measureReal_def,firstHit_mass ha,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hh, ENNReal.toReal_ofReal (by positivity)]

theorem hit_averages {a : ℝ} (ha : 2 ≤ a) :
    HasSum (fun j => (markColumn a).real (firstHit j)) 1 ∧
    HasSum (fun j => (markColumn a).real (firstHit j) * ((j:ℝ)+1)) a := by
  have h : 0 < a := by linarith
  have hh : 0 ≤ 1-1/a := sub_nonneg.mpr ((div_le_one h).mpr (by linarith))
  have hl : 1-1/a < 1 := sub_lt_self _ (by positivity)
  have hs := hasSum_geometric_of_lt_one hh hl
  have ht := hasSum_coe_mul_geometric_of_norm_lt_one (show ‖1-1/a‖ < 1 by
    rwa [Real.norm_of_nonneg hh])
  constructor
  · have hv := hs.mul_left (1/a)
    rw [sub_sub_cancel,mul_inv_cancel₀ (by positivity : 1/a ≠ 0)] at hv
    exact hv.congr_fun (fun j => hit_mass_real ha j)
  · have hv := (ht.add hs).mul_left (1/a)
    rw [sub_sub_cancel,show (1/a)*((1-1/a)/(1/a)^2+(1/a)⁻¹) = a by field_simp; ring] at hv
    exact hv.congr_fun (fun j => by rw [hit_mass_real ha j]; ring)

theorem real_union_of_series {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : ℕ → Set Ω} {f : ℕ → ℝ} {b : ℝ}
    (he : ∀ j, P.real (E j) ≤ f j) (hs : HasSum f b) :
    P.real (⋃ j, E j) ≤ b := by
  have hf (j : ℕ) := measureReal_nonneg.trans (he j)
  rw [← hs.tsum_eq]
  apply ENNReal.toReal_le_of_le_ofReal (tsum_nonneg hf)
  rw [ENNReal.ofReal_tsum_of_nonneg hf hs.summable]
  refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun j => ?_)
  exact (ofReal_measureReal (measure_ne_top P (E j))).ge.trans (ENNReal.ofReal_le_ofReal (he j))

end KacChapterSeven
