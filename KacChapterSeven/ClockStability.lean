import KacChapterSeven.GapParity
import KacChapterSeven.ClockWindow

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet KacSecondMomentLimitSet

theorem clockProcess_count {a : ℝ} (ha : 0 ≤ a) (x : Path) :
    {u | u ∈ clockWindow a ∧ clockProcess x u = 0}.ncard = gaussianIntervalZeroCount a (a+1) x := by
  apply Set.ncard_congr (fun u _ => gapClock u)
  · intro u hu
    exact ⟨clockWindow_image ha hu.1,hu.2⟩
  · intro u v hu hv huv
    exact gapClock_strict.injOn (ha.trans ((clockWindow_bounds ha).2 hu.1).1)
      (ha.trans ((clockWindow_bounds ha).2 hv.1).1) huv
  · intro v hv
    obtain ⟨⟨h₁,h₂⟩,hx⟩ := hv
    obtain ⟨u,hu,he⟩ := gapClock_surj (ha.trans h₁)
    refine ⟨u,⟨(clockWindow_iff ha (ha.trans (h₁.trans hu.1))).mpr ?_,?_⟩,he⟩
    · rw [he]; exact ⟨h₁,h₂⟩
    · rwa [clockProcess,he]

theorem clock_stable {a M δ : ℝ} (ha : 1 ≤ a) (hδ : 0 < δ) (hM : 0 ≤ M)
    {l : ℕ} (hl : M / ((l:ℝ)+1) ≤ δ) {x : Path}
    (h : x ∉ fixedGaussianCellBad a l δ M) {f : ℝ → ℝ} (hf : Continuous f)
    (he : ∀ u ∈ clockWindow a, JetClose (clockProcess x) f u (δ/4)) :
    {u | u ∈ clockWindow a ∧ f u = 0}.ncard = gaussianIntervalZeroCount a (a+1) x := by
  have ha' := zero_le_one.trans ha
  obtain ⟨h₁,h₂,h₃⟩ := fixedGaussianCellBad_good_transversality hδ hM hl h
  have hd : δ/4 < δ/2 := by linarith
  rw [←clockProcess_count ha']
  symm
  refine interval_ncard_eq_of_small_value_derivative_perturbation (by positivity : 0 < δ/2)
    (continuous_iff_continuousAt.mpr fun u => (clockProcess_deriv x u).continuousAt)
    hf ?_ ?_ (fun u hu => (he u hu).1.trans_lt hd) (fun u hu => (he u hu).2.trans_lt hd) ?_
  · rw [clockProcess,(unclock_spec ha').2]
    linarith
  · rw [clockProcess,(unclock_spec (show 0 ≤ a+1 by linarith)).2]
    linarith
  intro u hu hv
  rw [(clockProcess_deriv x u).deriv,abs_mul,div_eq_mul_inv]
  have h₄ := (gapClock_speed (ha.trans ((clockWindow_bounds ha').2 hu).1)).1
  exact mul_le_mul (h₃ (gapClock u) (clockWindow_image ha' hu) (hv.trans (half_le_self hδ.le)))
    (by rw [←one_div]; exact h₄.trans (le_abs_self _)) (by positivity) (abs_nonneg _)

theorem gap_cell_stability {T a : ℝ} (ha : 1 ≤ a) (hT : 0 < T)
    {Q : ℕ} {x : Path} (hX : x ∉ jetTest a (gapMesh Q T) (fineError Q T))
    (hd : x ∉ gapNormBad a (T^2)) {f : ℝ → ℝ} (hf : Continuous f)
    (he : ∀ u ∈ clockWindow a, JetClose (clockProcess x) f u (fineError Q T/4)) :
    {u | u ∈ clockWindow a ∧ f u = 0}.ncard = gaussianIntervalZeroCount a (a+1) x := by
  have hδ : 0 < fineError Q T := by unfold fineError; positivity
  refine clock_stable ha hδ (sq_nonneg T) (l:=gapMesh Q T) ?_
    (fun h => h.elim hX (fun h' => hd (Or.inl h'))) hf he
  simpa only [mul_one] using gaussianCellJetGrid_mesh (T^2) 1 hδ

end KacChapterSeven
