import KacChapterSeven.StageDyadicTail
import KacChapterSeven.UniformShallowTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet KacSecondMomentLimitSet

def centralReverse (ε : ℝ) (b : ℕ) : Set Path :=
  {x | ∃ n ∈ Finset.Ico (2^b) (2*2^b), (d+ε) * dyadicLogScale b <
    signedPolynomialWindowCount (reverseCoefficientPrefix n x) n (centralStart b) (centralEnd b)}

def centralForward (ε : ℝ) (b : ℕ) : Set Path :=
  {x | ∃ n ∈ Finset.Ico (2^b) (2*2^b), ε * dyadicLogScale b <
    |signedPolynomialWindowCount x n (centralStart b) (centralEnd b) - (1/π)*dyadicLogScale b|}

def UniformCentralTail (V : ℝ) (D : ℕ → Set Path) : Prop :=
  ∃ cut p : ℝ, 0 < cut ∧ 0 < p ∧ ∀ N₀ : ℕ, ∀ η > 0, ∀ᶠ m in atTop,
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], StageAtMost V ν →
      ∀ Q, CoupledToGaussian ν Q → (∀ n ≥ N₀, Q.real (signedPrefixFailure rowSign cut n) ≤ p) →
      (iidCoefficientMeasure ν).real (lateVisit D m) ≤ η

theorem uniform_central_reverse {V ε : ℝ} (hv : 0 < V) (he : 0 < ε) :
    UniformCentralTail V (centralReverse ε) := by
  classical
  obtain ⟨cut,p,hcut,hp,h⟩ := stage_dyadic_core_count_tail hv (by norm_num : (0 : ℝ) ≤ 1) he
  refine ⟨cut,p,hcut,hp,?_⟩
  intro N η hη
  obtain ⟨δ,hδ,hTail⟩ := h N
  obtain ⟨B,hB⟩ := eventually_atTop.mp (hTail.and
    (eventually_forward_core_geometry 1 (le_refl ((1:ℝ)/2000))))
  filter_upwards [eventually_ge_atTop B,
    uniform_late_visit (Ω := Path) (fun _ => (Real.exp_pos _).le)
      (summable_dyadicLogScale_exp hδ) hη] with m hm hlate
  intro ν _ hν Q hCouple hPrefix
  apply hlate
  intro b hb
  obtain ⟨ht,hg⟩ := hB b (hm.trans hb)
  specialize ht ν hν Q hCouple hPrefix
  let I := Finset.Ico (2 ^ b) (2 * 2 ^ b)
  let Bad (n : ℕ) := {ξ : Path | (d + ε) * dyadicLogScale b ≤
    signedPolynomialWindowCount ξ n (centralStart b) (centralEnd b)}
  let E (n : I) : Set Path := endpointCoefficientRow true n.val ⁻¹' Bad n.val
  have hEach (n : I) : (iidCoefficientMeasure ν).real (E n) ≤ Real.exp (-(1 + δ) * dyadicLogScale b) :=
    (measureReal_preimage_le_of_preserving (endpointCoefficientRow_preserving true n.val) (Bad n.val)).trans
      (ht n.val n.property (secondMomentCoreCellCount (dyadicLogScale b)) (centralStart b)
        (by rw [one_mul]; exact hg.2.2.2.2) le_rfl hg.2.2.2.1)
  have hsub : centralReverse ε b ⊆ ⋃ n : I, E n := by
    rintro x ⟨n,hn,hx⟩
    exact mem_iUnion.mpr ⟨⟨n,hn⟩,hx.le⟩
  apply (measureReal_mono hsub).trans
  apply (measureReal_iUnion_fintype_le E).trans
  apply (Finset.sum_le_sum (s := Finset.univ) fun n _ => hEach n).trans
  have hCard : I.card = 2 ^ b := by unfold I; rw [Nat.card_Ico]; omega
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hCard, nsmul_eq_mul,
    ← dyadicLogScale_exp, ← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

end KacChapterSeven
