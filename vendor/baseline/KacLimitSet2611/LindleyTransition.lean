import KacLimitSet2611.BlockIndependence
import KacLimitSet2611.Lindley

/-! Finite-history measurability and the time-homogeneous transition law of the
actual paired Lindley process, on the original coefficient probability space. -/

open MeasureTheory ProbabilityTheory

namespace KacLimitSet2611

theorem lindley_congr_prefix {a b : ℕ → ℝ} (n : ℕ)
    (h : ∀ j < n, a j = b j) : lindley a n = lindley b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [lindley, ih (fun j hj => h j (by omega)), h n (by omega)]

theorem measurable_lindley {Ω : Type*} [MeasurableSpace Ω]
    {a : ℕ → Ω → ℝ} (ha : ∀ j, Measurable (a j)) (n : ℕ) :
    Measurable (fun ω => lindley (fun j => a j ω) n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_const.max (ih.add (ha n))

theorem measurable_pairedLindley {Ω : Type*} [MeasurableSpace Ω]
    {u v : ℕ → Ω → ℝ} (hu : ∀ j, Measurable (u j))
    (hv : ∀ j, Measurable (v j)) (n : ℕ) :
    Measurable (fun ω => pairedLindley (fun j => u j ω) (fun j => v j ω) n) :=
  (measurable_lindley (fun j => (hu j).add (hv j)) n).prodMk
    (measurable_lindley (fun j => (hu j).sub (hv j)) n)

def extendFiniteCoefficients {N : ℕ} (x : Fin N → ℝ) (j : ℕ) : ℝ :=
  if h : j < N then x ⟨j, h⟩ else 0

theorem measurable_extendFiniteCoefficients (N j : ℕ) :
    Measurable (fun x : Fin N → ℝ => extendFiniteCoefficients x j) := by
  by_cases h : j < N
  · simp only [extendFiniteCoefficients, dif_pos h]
    exact measurable_pi_apply _
  · simp only [extendFiniteCoefficients, dif_neg h]
    exact measurable_const

theorem pairedLindley_extend_prefix (ξ : ℕ → ℝ) (σ : ℝ) (m n : ℕ) (hmn : m ≤ n) :
    pairedLindley
      (fun j => σ * extendFiniteCoefficients (fun k : Fin (2*n) => ξ k.val) (2*j+1))
      (fun j => σ * extendFiniteCoefficients (fun k : Fin (2*n) => ξ k.val) (2*j)) m =
    pairedLindley (fun j => σ * ξ (2*j+1)) (fun j => σ * ξ (2*j)) m := by
  apply Prod.ext
  · apply lindley_congr_prefix
    intro j hj
    simp only [extendFiniteCoefficients, dif_pos (by omega : 2*j+1 < 2*n),
      dif_pos (by omega : 2*j < 2*n)]
  · apply lindley_congr_prefix
    intro j hj
    simp only [extendFiniteCoefficients, dif_pos (by omega : 2*j+1 < 2*n),
      dif_pos (by omega : 2*j < 2*n)]

def pairedHistory {Ω : Type*} (ξ : ℕ → Ω → ℝ) (σ : ℝ) (n : ℕ) (ω : Ω) :
    Fin (n+1) → ℝ × ℝ :=
  fun k => pairedLindley (fun j => σ * ξ (2*j+1) ω) (fun j => σ * ξ (2*j) ω) k.val

theorem measurable_pairedHistory {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (ξ n)) (σ : ℝ) (n : ℕ) :
    Measurable (pairedHistory ξ σ n) := by
  apply measurable_pi_lambda
  intro k
  exact measurable_pairedLindley (fun j => (hmeas (2*j+1)).const_mul σ)
    (fun j => (hmeas (2*j)).const_mul σ) k.val

/-- The next noise is independent of the complete state history, including the current state. -/
theorem indep_pairedNoise_history {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (ξ n)) (hindep : iIndepFun ξ μ) (σ : ℝ) (n : ℕ) :
    IndepFun (fun ω => pairedNoise σ (ξ (2*n+1) ω) (ξ (2*n) ω))
      (pairedHistory ξ σ n) μ := by
  let F : (Fin (2*n) → ℝ) → Fin (n+1) → ℝ × ℝ := fun x k =>
    pairedLindley (fun j => σ * extendFiniteCoefficients x (2*j+1))
      (fun j => σ * extendFiniteCoefficients x (2*j)) k.val
  have hmF : Measurable F := by
    apply measurable_pi_lambda
    intro k
    exact measurable_pairedLindley
      (fun j => (measurable_extendFiniteCoefficients (2*n) (2*j+1)).const_mul σ)
      (fun j => (measurable_extendFiniteCoefficients (2*n) (2*j)).const_mul σ) k.val
  have hi := (indep_pairedNoise_past hmeas hindep σ n).comp measurable_id hmF
  have heq : (F ∘ (fun ω (j : Fin (2*n)) => ξ j.val ω)) = pairedHistory ξ σ n := by
    funext ω k
    exact pairedLindley_extend_prefix (fun j => ξ j ω) σ k.val n (by omega)
  rwa [heq] at hi

theorem indep_pairedNoise_state {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (ξ n)) (hindep : iIndepFun ξ μ) (σ : ℝ) (n : ℕ) :
    IndepFun (fun ω => pairedNoise σ (ξ (2*n+1) ω) (ξ (2*n) ω))
      (fun ω => pairedLindley (fun j => σ * ξ (2*j+1) ω)
        (fun j => σ * ξ (2*j) ω) n) μ :=
  (indep_pairedNoise_history hmeas hindep σ n).comp measurable_id
    (measurable_pi_apply (Fin.last n))

def reflectedNoiseStep (w z : ℝ × ℝ) : ℝ × ℝ :=
  (max 0 (w.1-z.1), max 0 (w.2-z.2))

theorem measurable_reflectedNoiseStep :
    Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => reflectedNoiseStep p.1 p.2) := by
  unfold reflectedNoiseStep
  fun_prop

theorem pairedLindley_step_eq_reflectedNoise (ξ : ℕ → ℝ) (σ : ℝ) (n : ℕ) :
    pairedLindley (fun j => σ * ξ (2*j+1)) (fun j => σ * ξ (2*j)) (n+1) =
      reflectedNoiseStep
        (pairedLindley (fun j => σ * ξ (2*j+1)) (fun j => σ * ξ (2*j)) n)
        (pairedNoise σ (ξ (2*n+1)) (ξ (2*n))) :=
  pairedLindley_step _ _ n

/-- Exact full-history transition law. The same noise law (block zero) is used at every time.
This gives the Markov transition identity, without a recurrence assertion. -/
theorem pairedLindley_history_transition_law {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (ξ n)) (hindep : iIndepFun ξ μ)
    (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ) (σ : ℝ) (n : ℕ) :
    μ.map (fun ω => (pairedHistory ξ σ n ω,
      pairedLindley (fun j => σ * ξ (2*j+1) ω) (fun j => σ * ξ (2*j) ω) (n+1))) =
    ((μ.map (pairedHistory ξ σ n)).prod
      (μ.map (fun ω => pairedNoise σ (ξ 1 ω) (ξ 0 ω)))).map
        (fun p => (p.1, reflectedNoiseStep (p.1 (Fin.last n)) p.2)) := by
  let Z : Ω → ℝ × ℝ := fun ω => pairedNoise σ (ξ (2*n+1) ω) (ξ (2*n) ω)
  let T : ((Fin (n+1) → ℝ × ℝ) × (ℝ × ℝ)) →
      ((Fin (n+1) → ℝ × ℝ) × (ℝ × ℝ)) :=
    fun p => (p.1, reflectedNoiseStep (p.1 (Fin.last n)) p.2)
  have hmZ : Measurable Z :=
    (measurable_pairedNoise_map σ).comp (measurable_coefficientBlock hmeas n)
  have hmT : Measurable T := by
    dsimp [T]
    have hm : Measurable (fun p : (Fin (n+1) → ℝ × ℝ) × (ℝ × ℝ) =>
        (p.1 (Fin.last n), p.2)) :=
      ((measurable_pi_apply (Fin.last n)).comp measurable_fst).prodMk measurable_snd
    exact measurable_fst.prodMk (measurable_reflectedNoiseStep.comp hm)
  have hjoint := (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pairedHistory hmeas σ n).aemeasurable hmZ.aemeasurable).mp
      (indep_pairedNoise_history hmeas hindep σ n).symm
  have hzlaw : μ.map Z = μ.map (fun ω => pairedNoise σ (ξ 1 ω) (ξ 0 ω)) := by
    simpa only [Nat.mul_zero, Nat.zero_add] using
      (identDistrib_pairedNoise hindep hident σ n 0).map_eq
  calc
    _ = (μ.map (fun ω => (pairedHistory ξ σ n ω, Z ω))).map T := by
      rw [Measure.map_map hmT ((measurable_pairedHistory hmeas σ n).prodMk hmZ)]
      congr 1
      funext ω
      apply Prod.ext
      · rfl
      · exact pairedLindley_step_eq_reflectedNoise (fun j => ξ j ω) σ n
    _ = _ := by rw [hjoint, hzlaw]

end KacLimitSet2611
