import KacLimitSet2611.ReflectedWalk

/-! Positive increments in one coordinate and nonnegative increments in the
other give a deterministic reset protocol, including for axis-supported laws. -/
open Set MeasureTheory

namespace KacLimitSet2611

def horizontalResetCone (r : ℝ) : Set (ℝ × ℝ) := {z | r ≤ z.1 ∧ 0 ≤ z.2}

def verticalResetCone (r : ℝ) : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ r ≤ z.2}

theorem measurableSet_horizontalResetCone (r : ℝ) : MeasurableSet (horizontalResetCone r) :=
  (measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_const measurable_snd)

theorem measurableSet_verticalResetCone (r : ℝ) : MeasurableSet (verticalResetCone r) :=
  (measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_const measurable_snd)

def reflectedResetBlock (r : ℝ) (m : ℕ) : Set (ℕ → ℝ × ℝ) :=
  {Z | (∀ i < m, Z i ∈ horizontalResetCone r) ∧
    (∀ i < m, Z (m+i) ∈ verticalResetCone r)}

theorem measurableSet_reflectedResetBlock (r : ℝ) (m : ℕ) :
    MeasurableSet (reflectedResetBlock r m) := by
  have heq : reflectedResetBlock r m =
      (⋂ i, ⋂ (_ : i < m), (fun Z : ℕ → ℝ × ℝ => Z i) ⁻¹' horizontalResetCone r) ∩
      (⋂ i, ⋂ (_ : i < m), (fun Z : ℕ → ℝ × ℝ => Z (m+i)) ⁻¹' verticalResetCone r) := by
    ext Z
    simp [reflectedResetBlock]
  rw [heq]
  exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ : i < m =>
    (measurableSet_horizontalResetCone r).preimage (measurable_pi_apply i)).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ : i < m =>
        (measurableSet_verticalResetCone r).preimage (measurable_pi_apply (m+i)))

private theorem max_zero_sub_le_of_le {x B z r : ℝ}
    (h : x ≤ max 0 B) (hz : r ≤ z) (hr : 0 ≤ r) :
    max 0 (x-z) ≤ max 0 (B-r) := by
  apply max_le (le_max_left _ _)
  by_cases hB : 0 ≤ B
  · rw [max_eq_right hB] at h
    exact (sub_le_sub h hz).trans (le_max_right _ _)
  · rw [max_eq_left (le_of_not_ge hB)] at h
    exact (show x-z ≤ 0 by linarith).trans (le_max_left _ _)

private theorem lindley_bound_on_block {a : ℕ → ℝ} {n m : ℕ} {L r : ℝ}
    (hL : lindley a n ≤ L) (hr : 0 ≤ r) (ha : ∀ i < m, a (n+i) ≤ -r) :
    lindley a (n+m) ≤ max 0 (L-(m:ℝ)*r) := by
  induction m with
  | zero => simpa using hL.trans (le_max_right 0 L)
  | succ m ih =>
    rw [Nat.add_succ,lindley]
    have h := max_zero_sub_le_of_le (z:=-a (n+m))
      (ih (fun i hi => ha i (hi.trans (Nat.lt_succ_self m))))
      (by linarith [ha m (Nat.lt_succ_self m)]) hr
    simpa only [sub_neg_eq_add,Nat.cast_succ,add_mul,one_mul,sub_sub] using h

/-- A block of \(2m\) steps sends every starting state in the square to the origin. -/
theorem reflectedWalk_eq_zero_of_resetBlock {Z : ℕ → ℝ × ℝ} {n m : ℕ} {L r : ℝ}
    (hr : 0 ≤ r) (hL : L ≤ (m:ℝ)*r)
    (hw : (reflectedWalk Z n).1 ≤ L ∧ (reflectedWalk Z n).2 ≤ L)
    (hblock : (fun i => Z (n+i)) ∈ reflectedResetBlock r m) :
    reflectedWalk Z (n+m+m) = (0,0) := by
  obtain ⟨hH,hV⟩ := hblock
  have hV' (i : ℕ) (hi : i < m) : Z (n+m+i) ∈ verticalResetCone r := by
    simpa only [Nat.add_assoc] using hV i hi
  have hF := lindley_bound_on_block hw.1 hr (fun i hi => neg_le_neg (hH i hi).1)
  have hS := lindley_bound_on_block (r:=0) hw.2 le_rfl
    (fun i hi => neg_le_neg (hH i hi).2)
  rw [max_eq_left (sub_nonpos.mpr hL)] at hF
  have hFend := lindley_bound_on_block (r:=0) hF le_rfl
    (fun i hi => neg_le_neg (hV' i hi).1)
  have hSbound := hS.trans
    (show max 0 (L-(m:ℝ)*0) ≤ L by
      rw [mul_zero,sub_zero,max_eq_right ((lindley_nonneg _ n).trans hw.2)])
  have hSend := lindley_bound_on_block hSbound hr (fun i hi => neg_le_neg (hV' i hi).2)
  rw [max_eq_left (sub_nonpos.mpr hL)] at hSend
  simp only [mul_zero,sub_zero,max_self] at hFend
  exact Prod.ext (le_antisymm hFend (lindley_nonneg _ _)) (le_antisymm hSend (lindley_nonneg _ _))

end KacLimitSet2611

