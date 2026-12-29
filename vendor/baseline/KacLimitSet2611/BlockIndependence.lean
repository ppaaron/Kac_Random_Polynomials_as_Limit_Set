import KacLimitSet2611.PairedNoiseMoments

/-! Independence of the actual odd/even coefficient blocks and their paired noise.
All random variables are functions on the original probability space. -/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory

namespace KacLimitSet2611

def coefficientBlock {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ × ℝ :=
  (ξ (2*n+1) ω, ξ (2*n) ω)

theorem measurable_coefficientBlock {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (ξ n)) (n : ℕ) :
    Measurable (coefficientBlock ξ n) :=
  (hmeas (2*n+1)).prodMk (hmeas (2*n))

/-- Regrouping a mutually independent family into rows preserves mutual independence. -/
theorem iIndepFun_curry_family {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {κ : ι → Type*}
    {X : (i : ι) → κ i → Ω → ℝ} (hm : ∀ i j, Measurable (X i j))
    (hi : iIndepFun (fun p : (i : ι) × κ i => X p.1 p.2) μ) :
    iIndepFun (fun i ω j => X i j ω) μ := by
  have hrow (i : ι) : iIndepFun (X i) μ := by
    exact hi.precomp (g := fun j => (⟨i, j⟩ : (i : ι) × κ i))
      (by intro j k h; simpa using h)
  haveI : ∀ i j, IsProbabilityMeasure (μ.map (X i j)) :=
    fun i j => isProbabilityMeasure_map (hm i j).aemeasurable
  haveI : ∀ i, IsProbabilityMeasure (μ.map (fun ω j => X i j ω)) :=
    fun i => isProbabilityMeasure_map (Measurable.aemeasurable (by fun_prop))
  have hflat := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun p : (i : ι) × κ i => hm p.1 p.2)).mp hi
  have heq : (MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) => ℝ)) ∘
      (fun ω (p : (i : ι) × κ i) => X p.1 p.2 ω) =
      (fun ω i j => X i j ω) := by
    rfl
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop), ← heq,
    ← Measure.map_map (by fun_prop) (by fun_prop), hflat,
    infinitePi_map_piCurry (fun i j => μ.map (X i j))]
  congrm infinitePi (fun i => ?_)
  exact ((iIndepFun_iff_map_fun_eq_infinitePi_map (hm i)).mp (hrow i)).symm

theorem iIndepFun_coefficientBlocks {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (ξ n)) (hindep : iIndepFun ξ μ) :
    iIndepFun (coefficientBlock ξ) μ := by
  have hinj : Function.Injective (fun p : (_n : ℕ) × Fin 2 => 2*p.1+p.2.val) := by
    intro p q h
    change 2*p.1+p.2.val = 2*q.1+q.2.val at h
    have hp := p.2.isLt
    have hq := q.2.isLt
    have hn : p.1 = q.1 := by omega
    cases p with
    | mk n a =>
      cases q with
      | mk m b =>
        dsimp at hn h
        subst m
        congr
        apply Fin.ext
        omega
  have hrows := iIndepFun_curry_family
    (fun n (j : Fin 2) => hmeas (2*n+j.val)) (hindep.precomp hinj)
  exact hrows.comp (fun _ p => (p 1, p 0)) (fun _ => by fun_prop)

theorem identDistrib_coefficientBlocks {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : ℕ → Ω → ℝ} (hindep : iIndepFun ξ μ)
    (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ) (n m : ℕ) :
    IdentDistrib (coefficientBlock ξ n) (coefficientBlock ξ m) μ μ := by
  haveI := hindep.isProbabilityMeasure
  exact ((hident (2*n+1)).trans (hident (2*m+1)).symm).prodMk
    ((hident (2*n)).trans (hident (2*m)).symm)
    (hindep.indepFun (by omega : 2*n+1 ≠ 2*n))
    (hindep.indepFun (by omega : 2*m+1 ≠ 2*m))

theorem measurable_pairedNoise_map (σ : ℝ) :
    Measurable (fun p : ℝ × ℝ => pairedNoise σ p.1 p.2) := by
  unfold pairedNoise
  fun_prop

theorem iIndepFun_pairedNoise {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (ξ n)) (hindep : iIndepFun ξ μ) (σ : ℝ) :
    iIndepFun (fun n ω => pairedNoise σ (ξ (2*n+1) ω) (ξ (2*n) ω)) μ :=
  (iIndepFun_coefficientBlocks hmeas hindep).comp
    (fun _ p => pairedNoise σ p.1 p.2) (fun _ => measurable_pairedNoise_map σ)

theorem identDistrib_pairedNoise {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : ℕ → Ω → ℝ} (hindep : iIndepFun ξ μ)
    (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ) (σ : ℝ) (n m : ℕ) :
    IdentDistrib (fun ω => pairedNoise σ (ξ (2*n+1) ω) (ξ (2*n) ω))
      (fun ω => pairedNoise σ (ξ (2*m+1) ω) (ξ (2*m) ω)) μ μ :=
  (identDistrib_coefficientBlocks hindep hident n m).comp (measurable_pairedNoise_map σ)

theorem indep_coefficientBlock_past {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (ξ n)) (hindep : iIndepFun ξ μ) (n : ℕ) :
    IndepFun (coefficientBlock ξ n) (fun ω (j : Fin (2*n)) => ξ j.val ω) μ := by
  let S : Finset ℕ := {2*n+1, 2*n}
  have hd : Disjoint S (Finset.range (2*n)) := by
    apply Finset.disjoint_left.mpr
    intro k hk hr
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
    have hr' := Finset.mem_range.mp hr
    rcases hk with hk | hk <;> omega
  have hi := hindep.indepFun_finset S (Finset.range (2*n)) hd hmeas
  let f : (S → ℝ) → ℝ × ℝ := fun p =>
    (p ⟨2*n+1, by simp [S]⟩, p ⟨2*n, by simp [S]⟩)
  let g : ((Finset.range (2*n)) → ℝ) → Fin (2*n) → ℝ := fun p j =>
    p ⟨j.val, Finset.mem_range.mpr j.isLt⟩
  exact hi.comp (show Measurable f by fun_prop)
    (show Measurable g by fun_prop)

theorem indep_pairedNoise_past {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (ξ n)) (hindep : iIndepFun ξ μ) (σ : ℝ) (n : ℕ) :
    IndepFun (fun ω => pairedNoise σ (ξ (2*n+1) ω) (ξ (2*n) ω))
      (fun ω (j : Fin (2*n)) => ξ j.val ω) μ :=
  (indep_coefficientBlock_past hmeas hindep n).comp
    (measurable_pairedNoise_map σ) measurable_id

end KacLimitSet2611
