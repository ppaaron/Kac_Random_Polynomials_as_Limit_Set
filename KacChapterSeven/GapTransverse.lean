import KacChapterSeven.GapPrecision

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet KacSecondMomentLimitSet

def gapNormFails (L : ℝ) (n : ℕ) : Set GapWorld :=
  ⋃ i ∈ gapLabels L n, ⋃ j ∈ Finset.range (gapCells L i.1),
    gapRef i ⁻¹' gapNormBad (cellStart L i.1 j) ((Real.log n)^2)

theorem gapNorm_sum {m b : Path} {L : ℝ} {P n : ℕ} {R : ℕ → Measure GapSample}
    (h : GapEnvironment m b L P n R) (hm : ∀ i, 2 ≤ m i)
    (hb : (∑ i ∈ gapLabels L n, (2*(gapCells L i.1:ℝ)+128)) ≤ 4*Real.log n)
    (ht : ∀ a : ℝ, gaussianCoefficientMeasure.real (gapNormBad a ((Real.log n)^2)) ≤
      Real.exp (-(8*Real.log n))) :
    (gapExperiment m R).real (gapNormFails L n) ≤
      4*Real.log n * Real.exp (-(8*Real.log n)) := by
  letI := h.world hm
  apply (measureReal_biUnion_finset_le _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply (measureReal_biUnion_finset_le _ _).trans
  refine (Finset.sum_le_card_nsmul _ _ (Real.exp (-(8*Real.log n))) ?_).trans ?_
  swap
  · rw [Finset.card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg (α:=ℝ) (gapCells L i.1))])
      (Real.exp_pos _).le
  intro j _
  rw [(h.refLaw hm i).measureReal_preimage (gapNormBad_meas _ _).nullMeasurableSet]
  exact ht _

def GapRegular (L η : ℝ) (Q n : ℕ) (z : GapWorld) :=
  z ∉ gapNormFails L n ∧
    gapTotal L n (gapFailed L (gapMesh Q (Real.log n)) (fineError Q (Real.log n))) z *
      Real.log (Real.log n) ≤ η * Real.log n

theorem gap_transverse {L η : ℝ} (hL : 30 ≤ L) (hη : 0 < η) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ᶠ n : ℕ in atTop, ∀ {m b : Path} {P : ℕ} {R : ℕ → Measure GapSample},
    GapEnvironment m b L P n R → (∀ i, 2 ≤ m i) →
    (gapExperiment m R).real {z | ¬GapRegular L η Q n z} ≤ (n:ℝ)^(-5:ℝ) := by
  obtain ⟨B,hB⟩ := exists_nat_gt (12/η)
  have hbe := (div_lt_iff₀ hη).mp hB
  use 128*B+4, by omega
  filter_upwards [gapCells_budget hL,tendsto_log_natCast_atTop.eventually gapNorm_tail,
    tendsto_log_natCast_atTop.eventually (eventually_ge_atTop 64),eventually_gt_atTop 1]
    with n hn ht hp hn' m b P R h hm
  letI := h.world hm
  let T := Real.log n
  have hT : 64 ≤ T := hp
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hpos : 0 < T := by linarith
  have hp' := grid_parameters B hp
  let U := gapFailed L (gapMesh (128*B+4) T) (fineError (128*B+4) T)
  let r := η*T / Real.log T
  have hu := h.gridTail hm (by positivity) hp'.1.le hp'.2.2.2.1 hp'.2.2.2.2 r
  have hs : {z | ¬GapRegular L η (128*B+4) n z} ⊆
      gapNormFails L n ∪ {z | r ≤ gapTotal L n U z} := by
    intro z hz
    by_cases hz' : z ∈ gapNormFails L n
    · exact Or.inl hz'
    exact Or.inr ((div_le_iff₀ hlog).mpr (le_of_not_ge (fun hf => hz ⟨hz',hf⟩)))
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    ((add_le_add (gapNorm_sum h hm hn ht) hu).trans ?_))
  have he : -(B*Real.log T)*r + (∑ i ∈ gapLabels L n, (2*(gapCells L i.1:ℝ)+128)) ≤ -(8*T) := by
    rw [show -(B*Real.log T)*r = -((B:ℝ)*η)*T by unfold r; field_simp]
    change _ ≤ 4*T at hn
    nlinarith only [hn,mul_lt_mul_of_pos_right hbe hpos]
  refine (add_le_add_right (Real.exp_le_exp.mpr he) _).trans ?_
  rw [Real.rpow_def_of_pos (by positivity : (0:ℝ)<n),show Real.log n * (-5) = 3*T + -(8*T)
    by unfold T; ring,Real.exp_add,←add_one_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hh := Real.add_one_le_exp T
  have hh2 := mul_le_mul hh hh (by positivity) (Real.exp_pos _).le
  rw [←Real.exp_add] at hh2
  apply le_trans _ (Real.exp_le_exp.mpr (show T+T ≤ 3*T by linarith))
  change 4*T+1 ≤ _
  nlinarith

end KacChapterSeven
