import KacChapterSeven.OutwardPositive

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet

def positiveFailure (ε : ℝ) (k : ℕ) := {x : Path | ∃ n : ℕ, height k ≤ n ∧
  x ∈ safeBefore k n ∧ ε < normalizedRootCount x (Icc 0 1) n}

theorem positiveFailure_small {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ k in atTop, outP.real (positiveFailure ε k) ≤ δ := by
  letI := outP_probability
  have hm (k : ℕ) : MeasurableSet (positiveFailure ε k) := by
    unfold positiveFailure
    simp only [setOf_exists,setOf_and]
    refine MeasurableSet.iUnion fun n => (MeasurableSet.const _).inter
      ((safe_meas _ _).inter (measurableSet_lt measurable_const ?_))
    exact ((Measurable.of_discrete : Measurable (fun t : ℕ => (t:ℝ))).comp
      (measurable_realRootCount_kacPolynomial_of_isCompact n isCompact_Icc)).div_const _
  have hp := measureReal_tendsto_zero_of_ae_eventually_notMem (P := outP) hm (by
    filter_upwards [selected_positive_bound] with u hu
    filter_upwards [hu ε he] with k hk
    rintro ⟨n,hn,hs,h⟩
    exact (not_lt_of_ge (hk n hn hs)) h)
  exact hp.eventually (eventually_le_nhds hd)

def lowerTrial (r k : ℕ) := prefixCut r k ∩ safeBefore k r ∩ suffix r ⁻¹' lateTrial k

theorem lowerTrial_prob {S : Finset ℕ} {B : Set (S → ℝ)} (hb : MeasurableSet B) :
    ∀ᶠ k in atTop, success/8/2 * outP.real (cylinder S B) ≤
      outP.real (cylinder S B ∩ lowerTrial (S.sup id + 1) k) := by
  let n := S.sup id + 1
  let A : Set Path := cylinder S B
  have ha : MeasurableSet A := hb.cylinder _
  filter_upwards [lateTrial_prob,safePrefix_mass ha n] with k ht hc
  have hd : DependsBefore n ((cylinder S B ∩ prefixCut n k) ∩ safeBefore k n) := by
    intro x y h
    exact and_congr (cylinder_prefix (Nat.lt_succ_self _) x y h) (safe_local k n x y h)
  rw [lowerTrial,← inter_assoc,← inter_assoc,prefix_suffix_probability
    ((ha.inter (prefixCut_meas n k)).inter (safe_meas k n)) hd (lateTrial_meas k)]
  exact (show success/8/2 * outP.real (cylinder S B) = outP.real A/2 * (success/8) by
    unfold A; ring).trans_le (mul_le_mul hc ht (div_nonneg success_positive.le (by norm_num))
      measureReal_nonneg)

def negativeFailure (ε : ℝ) (k n : ℕ) := {u : Path | u ∈ safeBefore k n ∧
  height k/4 < u n ∧ 1/(2*π) + ε < normalizedRootCount u (Icc (-1) 0) n}

/-- The remaining single-degree upper tail on the negative half.
Its probability must be negligible compared with the chance of a leading spike. -/
def NegativeHalfEstimate : Prop := ∀ ε > (0:ℝ), ∀ δ > (0:ℝ), ∀ᶠ k in atTop,
  ∀ n : ℕ, height k ≤ n → n ≤ 2*trials k → (trials k:ℝ) * outP.real (negativeFailure ε k n) ≤ δ

def negatives (ε : ℝ) (r k : ℕ) :=
  ⋃ l : Fin (trials k / 2), negativeFailure ε k (r + (trials k / 2 + l.val))

theorem negatives_small (h : NegativeHalfEstimate) {ε δ : ℝ} (he : 0 < ε)
    (hd : 0 < δ) (r : ℕ) : ∀ᶠ k in atTop, outP.real (negatives ε r k) ≤ δ := by
  filter_upwards [h ε he δ hd,lateTrial_size,height_tendsto.eventually
    (eventually_ge_atTop ((r:ℝ)+1))] with k hk hs hr
  have hu := hr.trans hs.1
  have hR : r+1 ≤ trials k/2 := by exact_mod_cast hu
  have ht : 0 < (trials k:ℝ) := Nat.cast_pos.mpr (by omega)
  let E := fun l : Fin (trials k / 2) => negativeFailure ε k (r + (trials k / 2 + l.val))
  have hh (l : Fin (trials k / 2)) : outP.real (E l) ≤ δ / trials k := by
    rw [le_div_iff₀ ht,mul_comm]
    exact hk _ (hs.1.trans (Nat.cast_le.mpr (by omega))) (by omega)
  apply (measureReal_iUnion_fintype_le E).trans
  apply (Finset.sum_le_sum fun l _ => hh l).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.div_le_self _ 2)) (by positivity)).trans
  exact le_of_eq (by field_simp)

end KacChapterSeven
