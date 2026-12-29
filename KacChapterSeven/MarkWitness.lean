import KacChapterSeven.MarkParity

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def pairWitness (G : ℕ → Set MarkColumns) (i : ℕ) (w : MarkColumns) : ℝ :=
  (G i ∩ G (i+1)).indicator (fun _ => (1:ℝ)) w +
  ((G i ∩ G (i+1)) ∩ likeParity i (i+1)).indicator (fun _ => (1:ℝ)) w

theorem pairWitness_bounds (G : ℕ → Set MarkColumns) (i : ℕ) (w : MarkColumns) :
    pairWitness G i w ∈ Icc (0:ℝ) 2 := by
  unfold pairWitness indicator
  split_ifs <;> norm_num

theorem pairWitness_meas {G : ℕ → Set MarkColumns} (hG : ∀ i, MeasurableSet (G i)) (i : ℕ) :
    Measurable (pairWitness G i) := by
  have hs := (hG i).inter (hG (i+1))
  exact (measurable_const.indicator hs).add
    (measurable_const.indicator (hs.inter (likeParity_meas _ _)))

theorem pairWitness_integrable {m : ℕ → ℝ} (hm : ∀ i, 2 ≤ m i)
    {G : ℕ → Set MarkColumns} (hG : ∀ i, MeasurableSet (G i)) (i : ℕ) :
    Integrable (pairWitness G i) (columns m) := by
  letI := columns_prob hm
  exact Integrable.of_bound (pairWitness_meas hG _).aestronglyMeasurable 2
    (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (pairWitness_bounds _ _ _).1]
      exact (pairWitness_bounds _ _ _).2)

/-- The factor of four allows two losses at either endpoint, without
assuming independence between goodness and the parity of the first mark. -/
theorem pairWitness_mean {m : ℕ → ℝ} (hm : ∀ i, 2 ≤ m i)
    {G : ℕ → Set MarkColumns} (hG : ∀ i, MeasurableSet (G i)) {i : ℕ}
    (hi : (columns m).real (G i)ᶜ ≤ 0.037)
    (hj : (columns m).real (G (i+1))ᶜ ≤ 0.037) :
    1.352 ≤ ∫ w, pairWitness G i w ∂columns m := by
  letI := columns_prob hm
  let A := G i ∩ G (i+1)
  let B := likeParity i (i+1)
  have ha : MeasurableSet A := (hG i).inter (hG _)
  have hab : MeasurableSet (A ∩ B) := ha.inter (likeParity_meas _ _)
  have hl : (columns m).real Aᶜ ≤ 0.037 + 0.037 := by
    rw [show Aᶜ = (G i)ᶜ ∪ (G (i+1))ᶜ from compl_inter _ _]
    exact (measureReal_union_le _ _).trans (add_le_add hi hj)
  have hsub : B ⊆ (A ∩ B) ∪ Aᶜ := by
    intro w hw
    by_cases h : w ∈ A
    · exact Or.inl ⟨h,hw⟩
    · exact Or.inr h
  have hb : 1/2 ≤ (columns m).real (A ∩ B) + (columns m).real Aᶜ :=
    (likeParity_lower hm (Nat.ne_of_lt (Nat.lt_succ_self i))).trans
      ((measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _))
  unfold pairWitness
  rw [integral_add ((integrable_const _).indicator ha) ((integrable_const _).indicator hab),
    integral_indicator_const _ ha,integral_indicator_const _ hab,smul_eq_mul,smul_eq_mul,mul_one,mul_one]
  have hc := measureReal_compl (μ := columns m) ha
  rw [probReal_univ] at hc
  linarith only [hb,hl,hc]

def clusterWitness (G : ℕ → Set MarkColumns) (R : Finset ℕ) (w : MarkColumns) :=
  ∑ i ∈ R, pairWitness G i w

theorem clusterWitness_bounds (G : ℕ → Set MarkColumns) (R : Finset ℕ) (w : MarkColumns) :
    clusterWitness G R w ∈ Icc (0:ℝ) (2 * R.card) := by
  refine ⟨Finset.sum_nonneg (fun i _ => (pairWitness_bounds G i w).1),?_⟩
  exact (Finset.sum_le_sum (s := R) (fun i _ => (pairWitness_bounds G i w).2)).trans
    (by simp [mul_comm])

theorem clusterWitness_mean {m : ℕ → ℝ} (hm : ∀ i, 2 ≤ m i)
    {G : ℕ → Set MarkColumns} (hG : ∀ i, MeasurableSet (G i)) {R : Finset ℕ}
    (hp : ∀ i ∈ R, (columns m).real (G i)ᶜ ≤ 0.037 ∧ (columns m).real (G (i+1))ᶜ ≤ 0.037) :
    1.352 * R.card ≤ ∫ w, clusterWitness G R w ∂columns m := by
  unfold clusterWitness
  rw [integral_finset_sum R (fun i _ => pairWitness_integrable hm hG i)]
  apply le_trans _ (Finset.sum_le_sum fun i hi =>
    pairWitness_mean hm hG (hp i hi).1 (hp i hi).2)
  simp [mul_comm]

end KacChapterSeven
