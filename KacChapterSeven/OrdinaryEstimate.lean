import KacChapterSeven.GroupsReduction
import KacChapterSeven.GapProductTilt
import KacChapterSeven.InwardJoint

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def groupAllowance (L : ℝ) (M n : ℕ) :=
  (2.004:ℝ) * M * (groupTops L M n).card

def GroupEstimate (m b : Path) (L θ : ℝ) (M n : ℕ) (R : ℕ → Measure GapSample) :=
  ∃ (Y : GapWorld → ℝ) (F : Set GapWorld),
    (gapExperiment m R).real F ≤ (n:ℝ)^(-4:ℝ) ∧
    ClusterCost ((gapTilt (Measure.infinitePi R) (gapArrayTotal L n) θ).prod (tableLaw m)) Y L n ∧
    ∀ᵐ z ∂gapExperiment m R, z ∉ F →
      cappedGroups m L M n (gapPoints L n b z) ≤ groupAllowance L M n + Y z

def OrdinaryEstimate (m b : Path) (L : ℝ) :=
  ∃ M : ℕ, 0 < M ∧ ∀ θ ∈ Ioc (0:ℝ) 3, ∀ P : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ R, GapEnvironment m b L P n R → GroupEstimate m b L θ M n R

theorem joint_of_ordinary {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (h : OrdinaryEstimate m b L) : InwardJoint L (inwardLaw m b) := by
  obtain ⟨M,hM,ht⟩ := h
  intro θ hθ ε hε
  have hm := all_scales hp (by linarith)
  obtain ⟨P,hP⟩ := gap_comparison hp hL (half_pos hε)
  letI := (inward_heavy hp hL).1
  letI : IsProbabilityMeasure (iidCoefficientMeasure (inwardLaw m b)) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => inwardLaw m b)))
  filter_upwards [hP,gap_environment hp hL P,ht θ hθ P,residual_tail hp hL hM (half_pos hε),
    groupTops_budget hL M,eventually_ge_atTop 7] with n hg hR hc hr hb hn
  obtain ⟨R,h⟩ := hR
  letI := h.world hm
  obtain ⟨Y,F,hF,hY,hw⟩ := hc R h
  let G := {z | gapTotal L n (rotatedCount L) z + ε/2*Real.log n < gapCount L n (gapPoints L n b z)}
  let E := gapPoints L n b ⁻¹' residualFailure m L (ε/2) M n
  have hu : MeasurePreserving (gapPoints L n b) (gapExperiment m R)
      (iidCoefficientMeasure (inwardLaw m b)) := h.coefficients hp hL (gapTrim n)
  refine ⟨GapWorld,inferInstance,gapExperiment m R,gapPoints L n b,rotatedCount L,Y,F ∪ G ∪ E,
    inferInstance,hu,h.gaps hm hL,?_,?_,?_⟩
  · refine (measureReal_union_le _ _).trans
      ((add_le_add ((measureReal_union_le _ _).trans (add_le_add hF (hg h)))
        ((preserved_bound hu _).trans hr)).trans ?_)
    have hn' : (7:ℝ) ≤ n := by exact_mod_cast hn
    rw [show (-4:ℝ) = -3-1 by norm_num,Real.rpow_sub_one (by positivity : (n:ℝ) ≠ 0)]
    field_simp
    linarith only [hn']
  · rw [h.shifted hm]
    exact hY
  filter_upwards [hw] with z hz
  intro he
  obtain ⟨⟨hf,hh⟩,he'⟩ := (not_or.mp he).imp_left not_or.mp
  have h₁ : gapCount L n (gapPoints L n b z) ≤ gapTotal L n (rotatedCount L) z +
      ε/2*Real.log n := le_of_not_gt hh
  have h₂ : inwardCap (gapPoints L n b z) n ≤ gapCount L n (gapPoints L n b z) +
      cappedGroups m L M n (gapPoints L n b z) + ε/2 * Real.log n := le_of_not_gt he'
  change groupAllowance L M n ≤ _ at hb
  linarith only [hz hf,h₁,h₂,hb]

theorem example_two_of_ordinary (h : ∀ᶠ L : ℝ in atTop, ∀ m b,
    InwardParameters L m b → OrdinaryEstimate m b L) : ExampleTwo := by
  apply example_two_of_joint
  filter_upwards [h,eventually_ge_atTop 30] with L hl hL m b hp
  exact joint_of_ordinary hp hL (hl _ _ hp)

theorem theorem_1_4_of_ordinary (h : ∀ᶠ L : ℝ in atTop, ∀ m b,
    InwardParameters L m b → OrdinaryEstimate m b L) : Theorem14 :=
  ⟨example_one_verified, example_two_of_ordinary h, example_three_verified⟩

end KacChapterSeven
