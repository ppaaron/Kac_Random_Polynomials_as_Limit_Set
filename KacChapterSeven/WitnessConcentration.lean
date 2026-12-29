import KacChapterSeven.WitnessTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem witness_exponent {v h : ℕ} {c A : ℝ} (hv : 0 < v) (hh : 0 < h) (hc : 0 < c)
    (hA : 0 < A) (hu : (h:ℝ) ≤ A * Real.sqrt v) :
    -((c*v)^2)/(2*(h:ℝ)^3) ≤ -(c^2/(2*A^3)*Real.sqrt v) := by
  have hv' : 0 < (v:ℝ) := Nat.cast_pos.mpr hv
  have hh' : 0 < (h:ℝ) := Nat.cast_pos.mpr hh
  rw [neg_div, neg_le_neg_iff]
  calc
    _ = (c*v)^2 / (2*(A * Real.sqrt v)^3) := by
      field_simp
      rw [show (4:ℕ)=2*2 from rfl, pow_mul,Real.sq_sqrt hv'.le]
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh'.le hu _) (by norm_num))

theorem clustered_lower_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → ℕ → Ω → ℝ} {H : ℕ → ℕ} {c A d : ℝ}
    (hc : 0 < c) (hA : 0 < A)
    (h : ∀ᶠ v : ℕ in atTop, 0 < H v ∧ (H v:ℝ) ≤ A * Real.sqrt v ∧
      (∀ k, Measurable (X v k)) ∧ iIndepFun (X v) P ∧
      (∀ k < H v, ∀ w, X v k w ∈ Icc (0:ℝ) (2*H v)) ∧
      d*v + c*v ≤ ∑ k ∈ Finset.range (H v), ∫ w, X v k w ∂P) :
    ∀ᵐ w ∂P, ∀ᶠ v : ℕ in atTop, d*v ≤ ∑ k ∈ Finset.range (H v), X v k w := by
  let E := fun v => {w | (∑ k ∈ Finset.range (H v), X v k w) < d*v}
  have hs : Summable (fun v => P.real (E v)) := by
    apply Summable.of_norm_bounded_eventually (cluster_exp_sum
      (show 0 < c^2/(2*A^3) by positivity))
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [h,eventually_gt_atTop 0] with v hv hv'
    obtain ⟨hh,hu,hm,hi,hb,he⟩ := hv
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (bounded_sum_tail hm hi hb (by positivity) he).trans
      (Real.exp_le_exp.mpr (witness_exponent hv' hh hc hA hu))
  filter_upwards [ae_eventually_notMem_of_summable_measureReal hs] with w hw
  exact hw.mono (fun v hv => le_of_not_gt hv)

theorem ordinary_witness_ae {m : ℕ → ℝ} (hm : ∀ i, 2 ≤ m i)
    {H : ℕ → ℕ} {A r : ℝ} (hA : 0 < A) (hr : 0 < r)
    {G : ℕ → ℕ → Set MarkColumns} {R : ℕ → ℕ → Finset ℕ}
    (h : ∀ᶠ v : ℕ in atTop, 0 < H v ∧ (H v:ℝ) ≤ A * Real.sqrt v ∧
      (∀ i, MeasurableSet (G v i)) ∧ iIndepFun (fun k => clusterWitness (G v) (R v k)) (columns m) ∧
      (∀ k < H v, (R v k).card ≤ H v ∧
        ∀ i ∈ R v k, (columns m).real (G v i)ᶜ ≤ 0.037 ∧
          (columns m).real (G v (i+1))ᶜ ≤ 0.037) ∧
      0.995*r*v ≤ ∑ k ∈ Finset.range (H v), ((R v k).card:ℝ)) :
    ∀ᵐ w ∂columns m, ∀ᶠ v : ℕ in atTop,
      1.34*r*v ≤ ∑ k ∈ Finset.range (H v), clusterWitness (G v) (R v k) w := by
  letI := columns_prob hm
  apply clustered_lower_ae (X := fun v k => clusterWitness (G v) (R v k))
    (show 0 < 0.005*r by positivity) hA
  filter_upwards [h] with v hv
  obtain ⟨hh,hu,hG,hi,hb,ht⟩ := hv
  refine ⟨hh,hu,fun k => Finset.measurable_sum _ (fun i _ => pairWitness_meas hG i),hi,?_,?_⟩
  · intro k hk w
    have hq := clusterWitness_bounds (G v) (R v k) w
    exact ⟨hq.1,hq.2.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hb k hk).1) (by norm_num))⟩
  · apply le_trans _ (Finset.sum_le_sum (fun k hk =>
      clusterWitness_mean hm hG (hb k (Finset.mem_range.mp hk)).2))
    rw [← Finset.mul_sum]
    linarith only [ht,mul_nonneg hr.le (Nat.cast_nonneg v)]

end KacChapterSeven
