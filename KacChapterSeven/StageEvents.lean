import KacChapterSeven.StageLocality
import KacSecondMomentLimitSet.EventualSetProbability
import KacLimitSet2611.MeasurableKacRootCounts

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet

abbrev Path := ℕ → ℝ
abbrev Test := ℕ → ℕ → Set Path

def budget (s : ℕ) : ℝ := (1/2:ℝ)^s

theorem budget_pos (s : ℕ) : 0 < budget s := by unfold budget; positivity

theorem budget_summable : Summable budget :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

def target (s : ℕ) : ℝ :=
  let q : ℚ := (exists_surjective_nat ℚ).choose (Nat.unpair s).1
  max (1 / π) (min q (1 / π + d))

theorem target_interval (s : ℕ) : target s ∈ Icc (1/π) (1/π + d) := by
  have hd : 0 < d := lt_trans (by positivity) d_gt_mean
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem target_repeats (q : ℚ) (hq : (q : ℝ) ∈ Icc (1/π) (1/π + d)) :
    ∃ᶠ s in atTop, target s = q := by
  obtain ⟨k,hk⟩ := (exists_surjective_nat ℚ).choose_spec q
  apply frequently_atTop.mpr
  intro n
  exact ⟨Nat.pair k n, Nat.right_le_pair _ _,
    by simp only [target, Nat.unpair_pair, hk, min_eq_left hq.2, max_eq_right hq.1]⟩

def hit (s a b : ℕ) : Set Path :=
  {ξ | ∃ n, a ≤ n ∧ n < b ∧ |normalizedRootCount ξ univ n - target s| < budget s}

theorem measurable_hit (s a b : ℕ) : MeasurableSet (hit s a b) := by
  simp only [hit, setOf_exists, setOf_and]
  exact MeasurableSet.iUnion fun n =>
    (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (measurableSet_lt ((measurable_normalizedRootCount_univ n).sub_const _).abs measurable_const))

/-- Every finite stage has, with arbitrarily high probability, a finite
window giving the next prescribed visit. -/
theorem finite_stage_hit {h L : ℕ → ℝ} (hp : SparseParameters h L) (s a : ℕ) :
    ∀ᶠ b : ℕ in atTop,
      (iidCoefficientMeasure (stageLaw h L s)).real (hit s a b)ᶜ ≤ budget s := by
  letI := stage_probability hp s
  let P := iidCoefficientMeasure (stageLaw h L s)
  have he : ∀ᵐ ξ ∂P, ∀ᶠ b in atTop, ξ ∈ (hit s a b)ᶜ ↔ ξ ∈ (∅ : Set Path) := by
    filter_upwards [finite_stage_roots hp s] with ξ hξ
    obtain ⟨φ,hφ,ht⟩ := (hξ.2.2.2.2.1 _).mpr (target_interval s)
    obtain ⟨k,hk,hk'⟩ := ((hφ.tendsto_atTop.eventually (eventually_ge_atTop a)).and
      ((Metric.tendsto_nhds.mp ht) _ (budget_pos s))).exists
    rw [Real.dist_eq] at hk'
    filter_upwards [eventually_gt_atTop (φ k)] with b hb
    have hx : ξ ∈ hit s a b := ⟨φ k,hk,hb,hk'⟩
    simp [hx]
  have ht := tendsto_measureReal_of_ae_eventually_mem_iff
    (fun b => (hit s a b)ᶜ) ∅ (fun b => (measurable_hit s a b).compl) MeasurableSet.empty he
  rw [measureReal_empty] at ht
  exact ht.eventually (eventually_le_nhds (budget_pos s))

def failures (A : Test) (s a : ℕ) : Set Path := {ξ | ∃ n, a ≤ n ∧ ξ ∉ A s n}

def LocalTest (A : Test) : Prop :=
  (∀ s n, MeasurableSet (A s n)) ∧ ∀ s n : ℕ, ∀ x y : Path,
    (∀ j ≤ n, x j = y j) → (x ∈ A s n ↔ y ∈ A s n)

theorem failures_meas {A : Test} (hm : LocalTest A) (s a : ℕ) :
    MeasurableSet (failures A s a) := by
  simp only [failures, setOf_exists, setOf_and]
  exact MeasurableSet.iUnion fun n => (MeasurableSet.const _).inter (hm.1 s n).compl

/-- Uniformity is needed only for the *next* amplitude, after the prefix has
been fixed. Nothing here assumes the limiting law has finite variance. -/
def UniformStep (h : ℕ → ℝ) (A : Test) : Prop :=
  ∀ L, SparseParameters h L → ∀ s : ℕ, ∃ b : ℕ,
    ∀ M, SparseParameters h M → (∀ i < s, M i = L i) →
    (iidCoefficientMeasure (stageLaw h M (s+1))).real (failures A (s+1) b) ≤ budget s

theorem count_eq_prefix {x y : Path} {n : ℕ} (he : ∀ j ≤ n, x j = y j) (B : Set ℝ) :
    normalizedRootCount x B n = normalizedRootCount y B n := by
  have hpoly : kacPolynomial x n = kacPolynomial y n := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [he i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  rw [normalizedRootCount, normalizedRootCount, hpoly]

end KacChapterSeven
