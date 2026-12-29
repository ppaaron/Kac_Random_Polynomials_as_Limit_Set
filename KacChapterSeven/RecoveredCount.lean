import KacChapterSeven.RecoveredJet

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet

def windowRoots (q : ℝ) (K n : ℕ) (y : Path) :=
  signedPolynomialWindowCount y n (shortStart n) (shortEnd q K) +
  signedPolynomialWindowCount (reverseKacCoefficients n y) n (shortStart n) (shortEnd q K)

def fullyRecovered (K n m : ℕ) (x y : Path) :=
  (∃ i ≤ n, y i ≠ 0) ∧ recovered K n m x y ∧
    recovered K n m (reverseKacCoefficients n x) (reverseKacCoefficients n y)

theorem recovered_count {q r : ℝ} (hq : 0 < q) (hr : q < r) (hr₁ : 1/2 < r) (hr₂ : r < 1) :
    ∀ᶠ K in atTop, ∀ (n : ℕ) (x y : Path) (g : BiPath) (c ε : ℝ), backgroundClose K x g →
      selectedDegree q c ε K n g → fullyRecovered K n (powerCount r K) x y →
      (1/π+c-2*ε)*shortLength q K - 6*ε*Real.log n ≤ windowRoots q K n y := by
  filter_upwards [recovered_close hq hr hr₁ hr₂,short_geometry hq (hr.trans hr₂)]
    with K h hg n x y g c ε hx hs hy
  obtain ⟨hn,hu,⟨⟨hf,hf'⟩,⟨hb,hb'⟩⟩,h₁,h₂⟩ := hs
  obtain ⟨hp,hm⟩ := hx.both hu
  have hz : ∃ i ≤ n, reverseKacCoefficients n y i ≠ 0 := by
    obtain ⟨i,hi,hi'⟩ := hy.1
    exact ⟨n-i,Nat.sub_le _ _,by rwa [reverseKacCoefficients,Nat.sub_sub_self hi]⟩
  have h₃ := hf _ (hg n hn hu) y hy.1 (h n hn hu _ _ _ hp hf' hy.2.1)
  have h₄ := hb _ (hg n hn hu) _ hz (h n hn hu _ _ _ hm hb' hy.2.2)
  have he : 2*shortEnd q K = shortLength q K := by unfold shortEnd; ring
  rw [he] at h₃ h₄
  unfold gaussianDegreeCenteredZeroCount at h₂
  unfold windowRoots
  linarith only [h₃,h₄,h₁,h₂]

theorem selected_degree_with_recovery {q r c ε δ : ℝ} (hc : d < c)
    (hcost : fraction*kacRate c < 1) (hq : 1/2 < q) (hq' : q < fraction)
    (hr : q < r) (hr' : r < 1) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ K in atTop, ∀ ν : Measure ℝ, ∀ [IsProbabilityMeasure ν],
      BoundedUnit (logHorizon (padIndex K)) ν →
      ∃ μ : Measure BackSample, IsProbabilityMeasure μ ∧
        MeasurePreserving backPath μ (iidCoefficientMeasure ν) ∧
        ∃ F : Set BackSample, MeasurableSet F ∧ μ.real F ≤ δ ∧
        ∀ p ∉ F, ∃ n : ℕ, K ≤ n ∧ n < 2*K ∧
          backgroundClose K (backPath p) (backGaussian p) ∧ bothGuard ε n (backGaussian p) ∧
          ∀ y, fullyRecovered K n (powerCount r K) (backPath p) y →
            (1/π+c-2*ε)*shortLength q K - 6*ε*Real.log n ≤ windowRoots q K n y := by
  filter_upwards [select_background hc hcost hq.le hq' he hd,
    recovered_count (by linarith : 0 < q) hr (hq.trans hr) hr'] with K hl ht ν _ hν
  obtain ⟨μ,hμ,hx,F,hF,hp,h⟩ := hl ν hν
  refine ⟨μ,hμ,hx,F,hF,hp,?_⟩
  intro p hpf
  obtain ⟨hg,n,hn⟩ := h p hpf
  exact ⟨n,hn.1,hn.2.1,hg,hn.2.2.1,fun y hy => ht n _ y _ c ε hg hn hy⟩

end KacChapterSeven
