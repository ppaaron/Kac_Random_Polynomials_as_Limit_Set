import KacLimitSet2611.ReflectedWalk

/-! Exact finite-time reversal identities for Lindley rectangles and quadrant survival.
Both open and closed boundaries are explicit. No cone-exit asymptotic is assumed or proved. -/

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace KacLimitSet2611

def quadrantSurvival (Z : ℕ → ℝ × ℝ) (x : ℝ × ℝ) (n : ℕ) : Prop :=
  ∀ k ≤ n, 0 ≤ x.1 + ∑ j ∈ range k, (Z j).1 ∧
    0 ≤ x.2 + ∑ j ∈ range k, (Z j).2

def openQuadrantSurvival (Z : ℕ → ℝ × ℝ) (x : ℝ × ℝ) (n : ℕ) : Prop :=
  ∀ k ≤ n, 0 < x.1 + ∑ j ∈ range k, (Z j).1 ∧
    0 < x.2 + ∑ j ∈ range k, (Z j).2

theorem lindley_lt_iff_suffix (a : ℕ → ℝ) (n : ℕ) (c : ℝ) :
    lindley a n < c ↔ ∀ k ≤ n, (∑ j ∈ Ico k n, a j) < c := by
  rw [lindley_eq_suffixMaximum]
  simp only [suffixMaximum, Finset.sup'_lt_iff, Finset.mem_range, Nat.lt_succ_iff]

theorem suffix_reversal_sum (a : ℕ → ℝ) {n k : ℕ} (hk : k ≤ n) :
    (∑ j ∈ Ico k n, a (n-1-j)) = ∑ j ∈ range (n-k), a j := by
  cases n with
  | zero =>
      have : k = 0 := by omega
      subst k
      simp
  | succ m =>
      simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.sub_self,
        Nat.Ico_zero_eq_range] using
        (sum_Ico_reflect a k (le_rfl : m+1 ≤ m+1))

theorem lindley_reversed_le_iff (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    lindley (fun j => -a (n-1-j)) n ≤ x ↔
      ∀ k ≤ n, 0 ≤ x + ∑ j ∈ range k, a j := by
  rw [lindley_le_iff]
  constructor
  · rintro ⟨hx, h⟩ k hk
    have ht := h (n-k) (Nat.sub_le _ _)
    rw [suffix_reversal_sum (fun j => -a j) (Nat.sub_le _ _), Nat.sub_sub_self hk,
      sum_neg_distrib] at ht
    linarith
  · intro h
    refine ⟨by simpa using h 0 (Nat.zero_le n), ?_⟩
    intro k hk
    rw [suffix_reversal_sum (fun j => -a j) hk, sum_neg_distrib]
    have ht := h (n-k) (Nat.sub_le _ _)
    linarith

theorem lindley_reversed_lt_iff (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    lindley (fun j => -a (n-1-j)) n < x ↔
      ∀ k ≤ n, 0 < x + ∑ j ∈ range k, a j := by
  rw [lindley_lt_iff_suffix]
  constructor
  · intro h k hk
    have ht := h (n-k) (Nat.sub_le _ _)
    rw [suffix_reversal_sum (fun j => -a j) (Nat.sub_le _ _), Nat.sub_sub_self hk,
      sum_neg_distrib] at ht
    linarith
  · intro h k hk
    rw [suffix_reversal_sum (fun j => -a j) hk, sum_neg_distrib]
    have ht := h (n-k) (Nat.sub_le _ _)
    linarith

theorem reflectedWalk_reversed_rectangle_iff (Z : ℕ → ℝ × ℝ) (x : ℝ × ℝ) (n : ℕ) :
    ((reflectedWalk (fun j => Z (n-1-j)) n).1 ≤ x.1 ∧
      (reflectedWalk (fun j => Z (n-1-j)) n).2 ≤ x.2) ↔ quadrantSurvival Z x n := by
  simp only [reflectedWalk, quadrantSurvival]
  rw [lindley_reversed_le_iff (fun j => (Z j).1),
    lindley_reversed_le_iff (fun j => (Z j).2)]
  constructor
  · rintro ⟨h1,h2⟩ k hk
    exact ⟨h1 k hk, h2 k hk⟩
  · intro h
    exact ⟨fun k hk => (h k hk).1, fun k hk => (h k hk).2⟩

theorem reflectedWalk_reversed_open_rectangle_iff (Z : ℕ → ℝ × ℝ)
    (x : ℝ × ℝ) (n : ℕ) :
    ((reflectedWalk (fun j => Z (n-1-j)) n).1 < x.1 ∧
      (reflectedWalk (fun j => Z (n-1-j)) n).2 < x.2) ↔ openQuadrantSurvival Z x n := by
  simp only [reflectedWalk, openQuadrantSurvival]
  rw [lindley_reversed_lt_iff (fun j => (Z j).1),
    lindley_reversed_lt_iff (fun j => (Z j).2)]
  constructor
  · rintro ⟨h1,h2⟩ k hk
    exact ⟨h1 k hk, h2 k hk⟩
  · intro h
    exact ⟨fun k hk => (h k hk).1, fun k hk => (h k hk).2⟩

/-- Reversing any finite iid block preserves its joint law. -/
theorem identDistrib_iid_finite_reversal {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {μ : Measure Ω} {Z : ℕ → Ω → E}
    (hi : iIndepFun Z μ) (hid : ∀ j, IdentDistrib (Z j) (Z 0) μ μ) (n : ℕ) :
    IdentDistrib (fun ω (i : Fin n) => Z (n-1-i.val) ω)
      (fun ω (i : Fin n) => Z i.val ω) μ μ := by
  apply identDistrib_iid_reindex hi hid
  · intro i j heq
    change n-1-i.val = n-1-j.val at heq
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  · exact Fin.val_injective

theorem identDistrib_reflectedWalk_reversal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ℕ → Ω → ℝ × ℝ}
    (hi : iIndepFun Z μ) (hid : ∀ j, IdentDistrib (Z j) (Z 0) μ μ) (n : ℕ) :
    IdentDistrib (fun ω => reflectedWalk (fun j => Z (n-1-j) ω) n)
      (fun ω => reflectedWalk (fun j => Z j ω) n) μ μ := by
  let F : (Fin n → ℝ × ℝ) → ℝ × ℝ := fun x => reflectedWalk (extendFiniteNoise x) n
  have hmF : Measurable F := measurable_reflectedWalk (measurable_extendFiniteNoise n) n
  have h := (identDistrib_iid_finite_reversal hi hid n).comp hmF
  have h1 : F ∘ (fun ω (i : Fin n) => Z (n-1-i.val) ω) =
      (fun ω => reflectedWalk (fun j => Z (n-1-j) ω) n) := by
    funext ω
    exact reflectedWalk_extend_prefix (fun j => Z (n-1-j) ω) n
  have h2 : F ∘ (fun ω (i : Fin n) => Z i.val ω) =
      (fun ω => reflectedWalk (fun j => Z j ω) n) := by
    funext ω
    exact reflectedWalk_extend_prefix (fun j => Z j ω) n
  rwa [h1,h2] at h

theorem iid_reflectedWalk_rectangle_probability {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ℕ → Ω → ℝ × ℝ}
    (hi : iIndepFun Z μ) (hid : ∀ j, IdentDistrib (Z j) (Z 0) μ μ)
    (x : ℝ × ℝ) (n : ℕ) :
    μ {ω | (reflectedWalk (fun j => Z j ω) n).1 ≤ x.1 ∧
      (reflectedWalk (fun j => Z j ω) n).2 ≤ x.2} =
      μ {ω | quadrantSurvival (fun j => Z j ω) x n} := by
  have hs : MeasurableSet {w : ℝ × ℝ | w.1 ≤ x.1 ∧ w.2 ≤ x.2} :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_snd measurable_const)
  have h := (identDistrib_reflectedWalk_reversal hi hid n).measure_mem_eq hs
  calc
    _ = μ {ω | (reflectedWalk (fun j => Z (n-1-j) ω) n).1 ≤ x.1 ∧
        (reflectedWalk (fun j => Z (n-1-j) ω) n).2 ≤ x.2} := h.symm
    _ = _ := congrArg μ (Set.ext fun ω =>
      reflectedWalk_reversed_rectangle_iff (fun j => Z j ω) x n)

theorem iid_reflectedWalk_open_rectangle_probability {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ℕ → Ω → ℝ × ℝ}
    (hi : iIndepFun Z μ) (hid : ∀ j, IdentDistrib (Z j) (Z 0) μ μ)
    (x : ℝ × ℝ) (n : ℕ) :
    μ {ω | (reflectedWalk (fun j => Z j ω) n).1 < x.1 ∧
      (reflectedWalk (fun j => Z j ω) n).2 < x.2} =
      μ {ω | openQuadrantSurvival (fun j => Z j ω) x n} := by
  have hs : MeasurableSet {w : ℝ × ℝ | w.1 < x.1 ∧ w.2 < x.2} :=
    (measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_lt measurable_snd measurable_const)
  have h := (identDistrib_reflectedWalk_reversal hi hid n).measure_mem_eq hs
  calc
    _ = μ {ω | (reflectedWalk (fun j => Z (n-1-j) ω) n).1 < x.1 ∧
        (reflectedWalk (fun j => Z (n-1-j) ω) n).2 < x.2} := h.symm
    _ = _ := congrArg μ (Set.ext fun ω =>
      reflectedWalk_reversed_open_rectangle_iff (fun j => Z j ω) x n)

end KacLimitSet2611
