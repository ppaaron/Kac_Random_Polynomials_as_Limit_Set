import KacLimitSet2611.IidTail
import KacLimitSet2611.LindleyTransition

/-! A reflected walk driven by arbitrary two-dimensional noise, with exact regeneration. -/

open MeasureTheory ProbabilityTheory

namespace KacLimitSet2611

def reflectedWalk (Z : ℕ → ℝ × ℝ) (n : ℕ) : ℝ × ℝ :=
  (lindley (fun j => -(Z j).1) n, lindley (fun j => -(Z j).2) n)

theorem reflectedWalk_zero (Z : ℕ → ℝ × ℝ) : reflectedWalk Z 0 = (0,0) := rfl

theorem reflectedWalk_step (Z : ℕ → ℝ × ℝ) (n : ℕ) :
    reflectedWalk Z (n+1) = reflectedNoiseStep (reflectedWalk Z n) (Z n) := by
  simp only [reflectedWalk, lindley, reflectedNoiseStep, sub_eq_add_neg]

theorem measurable_reflectedWalk {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℕ → Ω → ℝ × ℝ} (hm : ∀ j, Measurable (Z j)) (n : ℕ) :
    Measurable (fun ω => reflectedWalk (fun j => Z j ω) n) :=
  (measurable_lindley (fun j => (hm j).fst.neg) n).prodMk
    (measurable_lindley (fun j => (hm j).snd.neg) n)

theorem lindley_restart {a : ℕ → ℝ} {n : ℕ} (h : lindley a n = 0) (k : ℕ) :
    lindley a (n+k) = lindley (fun j => a (n+j)) k := by
  induction k with
  | zero => simpa [lindley] using h
  | succ k ih =>
      change max 0 (lindley a (n+k) + a (n+k)) =
        max 0 (lindley (fun j => a (n+j)) k + a (n+k))
      rw [ih]

theorem reflectedWalk_restart {Z : ℕ → ℝ × ℝ} {n : ℕ}
    (h : reflectedWalk Z n = (0,0)) (k : ℕ) :
    reflectedWalk Z (n+k) = reflectedWalk (fun j => Z (n+j)) k := by
  apply Prod.ext
  · exact lindley_restart (congrArg Prod.fst h) k
  · exact lindley_restart (congrArg Prod.snd h) k

theorem reflectedWalk_congr_prefix {Z Y : ℕ → ℝ × ℝ} (n : ℕ)
    (h : ∀ j < n, Z j = Y j) : reflectedWalk Z n = reflectedWalk Y n := by
  apply Prod.ext
  · exact lindley_congr_prefix n (fun j hj => congrArg (fun p => -p.1) (h j hj))
  · exact lindley_congr_prefix n (fun j hj => congrArg (fun p => -p.2) (h j hj))

def extendFiniteNoise {n : ℕ} (x : Fin n → ℝ × ℝ) (j : ℕ) : ℝ × ℝ :=
  if h : j < n then x ⟨j,h⟩ else (0,0)

theorem measurable_extendFiniteNoise (n j : ℕ) :
    Measurable (fun x : Fin n → ℝ × ℝ => extendFiniteNoise x j) := by
  by_cases h : j < n
  · simp only [extendFiniteNoise, dif_pos h]
    exact measurable_pi_apply _
  · simp only [extendFiniteNoise, dif_neg h]
    exact measurable_const

theorem reflectedWalk_extend_prefix (Z : ℕ → ℝ × ℝ) (n : ℕ) :
    reflectedWalk (extendFiniteNoise (fun i : Fin n => Z i.val)) n = reflectedWalk Z n := by
  apply reflectedWalk_congr_prefix
  intro j hj
  simp only [extendFiniteNoise, dif_pos hj]

/-- The current position is independent of the entire future driving sequence. -/
theorem indep_reflectedWalk_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ℕ → Ω → ℝ × ℝ}
    (hm : ∀ j, Measurable (Z j)) (hi : iIndepFun Z μ) (n : ℕ) :
    IndepFun (fun ω => reflectedWalk (fun j => Z j ω) n)
      (fun ω j => Z (n+j) ω) μ := by
  let F : (Fin n → ℝ × ℝ) → ℝ × ℝ := fun x => reflectedWalk (extendFiniteNoise x) n
  have hmF : Measurable F := measurable_reflectedWalk (measurable_extendFiniteNoise n) n
  have h := (indep_iid_prefix_tail hm hi n).comp hmF measurable_id
  have heq : F ∘ (fun ω (i : Fin n) => Z i.val ω) =
      (fun ω => reflectedWalk (fun j => Z j ω) n) := by
    funext ω
    exact reflectedWalk_extend_prefix (fun j => Z j ω) n
  rwa [heq] at h

/-- The generic walk is exactly the existing paired coefficient process. -/
theorem reflectedWalk_pairedNoise (ξ : ℕ → ℝ) (σ : ℝ) (n : ℕ) :
    reflectedWalk (fun j => pairedNoise σ (ξ (2*j+1)) (ξ (2*j))) n =
      pairedLindley (fun j => σ * ξ (2*j+1)) (fun j => σ * ξ (2*j)) n := by
  unfold reflectedWalk pairedLindley pairedNoise
  congr 1 <;> congr 1 <;> funext j <;> ring

end KacLimitSet2611
