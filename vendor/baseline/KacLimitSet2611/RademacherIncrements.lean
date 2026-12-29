import KacLimitSet2611.ConstantMagnitude
import KacLimitSet2611.Lindley

/-! The four axis increments and the exact reflection rule for symmetric signs.
These finite law and transition identities do not assert random-walk recurrence. -/

open MeasureTheory ProbabilityTheory Filter

namespace KacLimitSet2611

def pairedIncrement (u v : ℝ) : ℝ × ℝ := (u + v, u - v)

theorem pairedIncrement_eq_iff (u v a b : ℝ) :
    pairedIncrement u v = (a + b, a - b) ↔ u = a ∧ v = b := by
  simp only [pairedIncrement, Prod.mk.injEq]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem independent_sign_pair_mass {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → ℝ} (hind : IndepFun X Y μ)
    {a b : ℝ} (hXa : μ.real {ω | X ω = a} = 1 / 2)
    (hYb : μ.real {ω | Y ω = b} = 1 / 2) :
    μ.real {ω | X ω = a ∧ Y ω = b} = 1 / 4 := by
  have he := hind.measure_inter_preimage_eq_mul {a} {b}
    (measurableSet_singleton a) (measurableSet_singleton b)
  have hr := congrArg ENNReal.toReal he
  change (μ {ω | X ω = a ∧ Y ω = b}).toReal =
    (μ {ω | X ω = a} * μ {ω | Y ω = b}).toReal at hr
  rw [ENNReal.toReal_mul] at hr
  change μ.real {ω | X ω = a ∧ Y ω = b} =
    μ.real {ω | X ω = a} * μ.real {ω | Y ω = b} at hr
  rw [hr, hXa, hYb]
  norm_num

theorem pairedIncrement_atom_mass {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → ℝ} (hind : IndepFun X Y μ)
    {a b : ℝ} (hXa : μ.real {ω | X ω = a} = 1 / 2)
    (hYb : μ.real {ω | Y ω = b} = 1 / 2) :
    μ.real {ω | pairedIncrement (X ω) (Y ω) = (a + b, a - b)} = 1 / 4 := by
  simp_rw [pairedIncrement_eq_iff]
  exact independent_sign_pair_mass hind hXa hYb

theorem four_axis_masses {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → ℝ} (hind : IndepFun X Y μ)
    (hX : μ.real {ω | X ω = 1} = 1 / 2 ∧ μ.real {ω | X ω = -1} = 1 / 2)
    (hY : μ.real {ω | Y ω = 1} = 1 / 2 ∧ μ.real {ω | Y ω = -1} = 1 / 2) :
    μ.real {ω | pairedIncrement (X ω) (Y ω) = (2, 0)} = 1 / 4 ∧
    μ.real {ω | pairedIncrement (X ω) (Y ω) = (-2, 0)} = 1 / 4 ∧
    μ.real {ω | pairedIncrement (X ω) (Y ω) = (0, 2)} = 1 / 4 ∧
    μ.real {ω | pairedIncrement (X ω) (Y ω) = (0, -2)} = 1 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := pairedIncrement_atom_mass hind hX.1 hY.1
    norm_num at h ⊢
    exact h
  · have h := pairedIncrement_atom_mass hind hX.2 hY.2
    norm_num at h ⊢
    exact h
  · have h := pairedIncrement_atom_mass hind hX.1 hY.2
    norm_num at h ⊢
    exact h
  · have h := pairedIncrement_atom_mass hind hX.2 hY.1
    norm_num at h ⊢
    exact h

theorem ae_four_axis_support {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → ℝ}
    (hX : ∀ᵐ ω ∂μ, X ω = 1 ∨ X ω = -1)
    (hY : ∀ᵐ ω ∂μ, Y ω = 1 ∨ Y ω = -1) :
    ∀ᵐ ω ∂μ, pairedIncrement (X ω) (Y ω) ∈
      ({(2, 0), (-2, 0), (0, 2), (0, -2)} : Set (ℝ × ℝ)) := by
  filter_upwards [hX, hY] with ω hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> norm_num [pairedIncrement, hx, hy]

def reflectedAxisStep (i j : ℕ) (positiveOdd positiveEven : Bool) : ℕ × ℕ :=
  match positiveOdd, positiveEven with
  | true, true => (i + 1, j)
  | false, false => (i - 1, j)
  | true, false => (i, j + 1)
  | false, true => (i, j - 1)

theorem max_zero_twice_sub_two (i : ℕ) :
    max (0 : ℝ) (2 * (i : ℝ) - 2) = 2 * ((i - 1 : ℕ) : ℝ) := by
  cases i with
  | zero => norm_num
  | succ i =>
      push_cast
      rw [show 2 * ((i : ℝ) + 1) - 2 = 2 * i by ring]
      exact max_eq_right (by positivity)

/-- The paper's doubled lattice state follows the exact four reflected steps,
including self-loops at a boundary when a negative move is forbidden. -/
theorem pairedLindley_reflected_axis_step {u v : ℕ → ℝ} {n i j : ℕ}
    (hstate : pairedLindley u v n = (2 * (i : ℝ), 2 * (j : ℝ)))
    (a b : Bool) (hu : u n = if a then 1 else -1) (hv : v n = if b then 1 else -1) :
    pairedLindley u v (n + 1) =
      (2 * ((reflectedAxisStep i j a b).1 : ℝ),
       2 * ((reflectedAxisStep i j a b).2 : ℝ)) := by
  rw [pairedLindley_step, hstate, hu, hv]
  cases a <;> cases b <;> cases i <;> cases j <;>
    norm_num [reflectedAxisStep] <;> ring_nf <;>
    first
      | rfl
      | positivity
      | (apply max_eq_right; positivity)
      | (constructor <;> first | trivial | positivity | (apply max_eq_right; positivity))

end KacLimitSet2611
