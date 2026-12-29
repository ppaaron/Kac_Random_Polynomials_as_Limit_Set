import KacLimitSet2611.ReflectedWalk

/-! Freeze the same reflected walk on its first exit from a specified set,
starting at a deterministic time in the original walk. -/
open MeasureTheory ProbabilityTheory Set

namespace KacLimitSet2611

open Classical in
noncomputable def stoppedReflectedWalk (D : Set (ℝ × ℝ)) (Z : ℕ → ℝ × ℝ)
    (N : ℕ) : ℕ → ℝ × ℝ
  | 0 => reflectedWalk Z N
  | t+1 => if stoppedReflectedWalk D Z N t ∈ D then
      reflectedNoiseStep (stoppedReflectedWalk D Z N t) (Z (N+t))
    else stoppedReflectedWalk D Z N t

theorem measurable_stoppedReflectedWalk {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℕ → Ω → ℝ × ℝ} (hm : ∀ j, Measurable (Z j))
    {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) (N t : ℕ) :
    Measurable (fun ω => stoppedReflectedWalk D (fun j => Z j ω) N t) := by
  induction t with
  | zero => exact measurable_reflectedWalk hm N
  | succ t ih =>
    exact Measurable.ite (ih hD)
      (measurable_reflectedNoiseStep.comp (ih.prodMk (hm (N+t)))) ih

theorem stoppedReflectedWalk_congr_prefix (D : Set (ℝ × ℝ)) (N t : ℕ)
    {Z Y : ℕ → ℝ × ℝ} (h : ∀ j < N+t, Z j = Y j) :
    stoppedReflectedWalk D Z N t = stoppedReflectedWalk D Y N t := by
  induction t with
  | zero =>
    apply reflectedWalk_congr_prefix
    simpa only [Nat.add_zero] using h
  | succ t ih =>
    have h₀ := ih (fun j hj => h j (by omega))
    have h₁ : Z (N+t)=Y (N+t) := h _ (by omega)
    rw [stoppedReflectedWalk,stoppedReflectedWalk,h₀,h₁]

theorem stoppedReflectedWalk_extend_prefix (D : Set (ℝ × ℝ))
    (Z : ℕ → ℝ × ℝ) (N t : ℕ) :
    stoppedReflectedWalk D (extendFiniteNoise (fun i : Fin (N+t) => Z i.val)) N t =
      stoppedReflectedWalk D Z N t := by
  apply stoppedReflectedWalk_congr_prefix
  intro j hj
  simp only [extendFiniteNoise,dif_pos hj]

theorem indep_stoppedReflectedWalk_next {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ℕ → Ω → ℝ × ℝ}
    (hm : ∀ j, Measurable (Z j)) (hi : iIndepFun Z μ)
    {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) (N t : ℕ) :
    IndepFun (fun ω => stoppedReflectedWalk D (fun j => Z j ω) N t) (Z (N+t)) μ := by
  let F : (Fin (N+t) → ℝ × ℝ) → ℝ × ℝ :=
    fun x => stoppedReflectedWalk D (extendFiniteNoise x) N t
  have hF : Measurable F := measurable_stoppedReflectedWalk (measurable_extendFiniteNoise (N+t)) hD N t
  have h := (indep_iid_prefix_tail hm hi (N+t)).comp hF (measurable_pi_apply (0:ℕ))
  have h₁ : F ∘ (fun ω (i : Fin (N+t)) => Z i.val ω) =
      (fun ω => stoppedReflectedWalk D (fun j => Z j ω) N t) := by
    funext ω
    exact stoppedReflectedWalk_extend_prefix D (fun j => Z j ω) N t
  simpa only [h₁,Function.comp_def,Nat.add_zero] using h

theorem stoppedReflectedWalk_eq_at_first_exit
    (D : Set (ℝ × ℝ)) (Z : ℕ → ℝ × ℝ) (N t : ℕ)
    (h : ∀ j < t, reflectedWalk Z (N+j) ∈ D) :
    stoppedReflectedWalk D Z N t = reflectedWalk Z (N+t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he := ih (fun j hj => h j (hj.trans (Nat.lt_succ_self _)))
    rw [stoppedReflectedWalk,he,if_pos (h t (Nat.lt_succ_self _)),Nat.add_succ,reflectedWalk_step]

end KacLimitSet2611

