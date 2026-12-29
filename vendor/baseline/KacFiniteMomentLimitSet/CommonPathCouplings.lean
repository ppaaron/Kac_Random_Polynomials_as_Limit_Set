import KacFiniteMomentLimitSet.CountableCouplingGluing
import Mathlib.Probability.IdentDistrib

set_option autoImplicit false

/-! Attach countably many complete original coupling spaces to a single
common statistic. Retaining their full marginals transfers even arbitrary
outer-measure tail bounds, without a hidden measurability assumption. -/

open MeasureTheory ProbabilityTheory

universe u

namespace KacFiniteMomentLimitSet

theorem exists_countable_extension_with_common_statistic {A : Type u} {Ω : ℕ → Type u}
    [MeasurableSpace A] [MeasurableEq A] [Nonempty A]
    [∀ n, MeasurableSpace (Ω n)] [∀ n, StandardBorelSpace (Ω n)] [∀ n, Nonempty (Ω n)]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : (n : ℕ) → Ω n → A) (hX : ∀ n, MeasurePreserving (X n) (P n) μ) :
    ∃ R : Measure (A × ((n : ℕ) → Ω n)), IsProbabilityMeasure R ∧
      MeasurePreserving Prod.fst R μ ∧
      (∀ n, MeasurePreserving (fun z => z.2 n) R (P n)) ∧
      ∀ᵐ z ∂ R, ∀ n, z.1 = X n (z.2 n) := by
  let f (n : ℕ) (ω : Ω n) := (X n ω, ω)
  have hf (n : ℕ) : Measurable (f n) := (hX n).measurable.prodMk measurable_id
  let Q (n : ℕ) := (P n).map (f n)
  letI (n : ℕ) : IsProbabilityMeasure (Q n) := Measure.isProbabilityMeasure_map (hf n).aemeasurable
  have hFirst (n : ℕ) : (Q n).map Prod.fst = μ := by
    dsimp only [Q]
    rw [Measure.map_map measurable_fst (hf n)]
    exact (hX n).map_eq
  obtain ⟨R, hR, hFirstR, hPairs⟩ := glue_countable_couplings_over_common_marginal μ Q hFirst
  letI : IsProbabilityMeasure R := hR
  have hPair (n : ℕ) : MeasurePreserving (fun z => (z.1, z.2 n)) R (Q n) := ⟨by fun_prop, hPairs n⟩
  have hCoords (n : ℕ) : MeasurePreserving (fun z => z.2 n) R (P n) := by
    refine ⟨by fun_prop, ?_⟩
    have h := congrArg (fun M : Measure (A × Ω n) => M.map Prod.snd) (hPairs n)
    change (R.map (fun z => (z.1, z.2 n))).map Prod.snd = (Q n).map Prod.snd at h
    rw [Measure.map_map measurable_snd (hPair n).measurable] at h
    dsimp only [Q] at h
    rw [Measure.map_map measurable_snd (hf n)] at h
    simpa only [f, Function.comp_def, Measure.map_id'] using h
  refine ⟨R, hR, ⟨measurable_fst, hFirstR⟩, hCoords, ae_all_iff.mpr ?_⟩
  intro n
  have hSet : MeasurableSet {z : A × Ω n | z.1 = X n z.2} :=
    measurableSet_eq_fun measurable_fst ((hX n).measurable.comp measurable_snd)
  have hGraph : ∀ᵐ z ∂Q n, z.1 = X n z.2 := by
    apply (ae_map_iff (hf n).aemeasurable hSet).mpr
    exact ae_of_all _ (fun _ => rfl)
  exact (hPair n).quasiMeasurePreserving.ae hGraph

theorem indepFun_comp_of_preserving {Ω Λ A B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Measure Λ} [IsProbabilityMeasure R]
    {W : Λ → Ω} (hW : MeasurePreserving W R P) {f : Ω → A} {g : Ω → B}
    (hf : Measurable f) (hg : Measurable g) (hInd : IndepFun f g P) :
    IndepFun (fun z => f (W z)) (fun z => g (W z)) R := by
  apply indepFun_of_identDistrib_pair hInd
  refine ⟨(hf.prodMk hg).aemeasurable, ((hf.comp hW.measurable).prodMk (hg.comp hW.measurable)).aemeasurable, ?_⟩
  change P.map (fun ω => (f ω, g ω)) = R.map ((fun ω => (f ω, g ω)) ∘ W)
  rw [← Measure.map_map (hf.prodMk hg) hW.measurable, hW.map_eq]

theorem common_statistic_independence {Ω Λ A B C : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Measure Λ} [IsProbabilityMeasure R]
    {W : Λ → Ω} (hW : MeasurePreserving W R P) {X : Λ → A} {Y : Ω → A}
    (hY : Measurable Y) (hMatch : ∀ᵐ z ∂ R, X z = Y (W z))
    {D : A → B} (hD : Measurable D) {G : Ω → C} (hG : Measurable G)
    (hInd : IndepFun (fun ω => D (Y ω)) G P) :
    IndepFun (fun z => D (X z)) (fun z => G (W z)) R := by
  have h := indepFun_comp_of_preserving hW (hD.comp hY) hG hInd
  exact h.congr (hMatch.mono (fun z hz => congrArg D hz.symm)) (ae_of_all _ (fun _ => rfl))

theorem measureReal_preimage_le_of_preserving {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Measure Λ} [IsProbabilityMeasure R]
    {W : Λ → Ω} (hW : MeasurePreserving W R P) (E : Set Ω) :
    R.real (W ⁻¹' E) ≤ P.real E := by
  apply ENNReal.toReal_mono (measure_ne_top P E)
  have h := Measure.le_map_apply hW.aemeasurable E
  rwa [hW.map_eq] at h

end KacFiniteMomentLimitSet
