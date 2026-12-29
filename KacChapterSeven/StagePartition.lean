import KacChapterSeven.UniformEndpoint
import KacSecondMomentLimitSet.ForwardRootPartition
import KacSecondMomentLimitSet.SecondMomentExteriorPartition
import KacSecondMomentLimitSet.EndpointCoreCover

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet
open KacFiniteMomentLimitSet

def centralStart (b : ℕ) := 3 * Real.log (dyadicLogScale b)
def centralEnd (b : ℕ) := centralStart b + (secondMomentCoreCellCount (dyadicLogScale b) : ℝ)

def shallowBad (δ : ℝ) (b : ℕ) : Set Path :=
  {x | ∃ n ∈ Finset.Ico (2^b) (2*2^b), ∃ r : Bool,
    δ * dyadicLogScale b < forwardSignedRootCount (endpointCoefficientRow r n x) n
      (Icc 0 (Real.tanh (centralStart b)))}

def centralBad (δ : ℝ) (b : ℕ) : Set Path :=
  {x | ∃ n ∈ Finset.Ico (2^b) (2*2^b),
    δ * dyadicLogScale b <
      |signedPolynomialWindowCount x n (centralStart b) (centralEnd b) - (1/π)*dyadicLogScale b| ∨
    (d+δ) * dyadicLogScale b <
      signedPolynomialWindowCount (reverseCoefficientPrefix n x) n (centralStart b) (centralEnd b)}

theorem central_le_inner (x : Path) (n : ℕ) {a b : ℝ} (ha : 0 < a) :
    signedPolynomialWindowCount x n a b ≤
      (realRootCount (kacPolynomial x n) (Icc (-1) 1) : ℝ) := by
  by_cases hp : kacPolynomial x n = 0
  · have hn : kacPolynomial (alternatingKacCoefficients x) n = 0 := by
      rw [kacPolynomial_eq_zero_iff]
      exact fun i hi => by rw [alternatingKacCoefficients,(kacPolynomial_eq_zero_iff x n).mp hp i hi,mul_zero]
    rw [← forwardSignedRootCount_core,forwardSignedRootCount,hp,hn]
    simp [realRootCount_zero]
  · have hh := mt (kacPolynomial_eq_zero_iff x n).mpr hp
    push Not at hh
    obtain ⟨j,hj,hx⟩ := hh
    exact signed_core_count_le_inner hp
      (kacPolynomial_signed_ne_zero hj hx (by norm_num : (-1:ℝ) ≠ 0)) ha

theorem reverse_initial_count (x : Path) (n : ℕ) (A : Set ℝ) :
    forwardSignedRootCount (endpointCoefficientRow true n x) n A = reversedSignedRootCount x n A := by
  rw [forwardSignedRootCount_rowSign_sum,reversedSignedRootCount_eq_sum_rowSigns]
  rfl

theorem stage_partition {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ b in atTop, ∀ x : Path, x ∉ edgeFailure 3 δ b → x ∉ shallowBad δ b →
    x ∉ centralBad δ b → ∀ n ∈ Finset.Ico (2^b) (2*2^b),
      |normalizedRootCount x (Icc (-1) 1) n - 1/π| ≤ 8 * δ ∧
        normalizedRootCount x {y | 1 < |y|} n ≤ d + 8 * δ := by
  filter_upwards [secondMomentCore_endpoint_cover,
    dyadicLogScale_tendsto.eventually (eventually_gt_atTop (1:ℝ)),
    dyadicLogScale_tendsto.eventually (eventually_ge_atTop ((1/π)*Real.log 2/δ))]
    with b hcover ht hl
  intro x hedge hshallow hcentral n hn
  let T := dyadicLogScale b
  let a := centralStart b
  let e := centralEnd b
  have ha : 0 < a := mul_pos (by norm_num) (Real.log_pos ht)
  have hh (r : Bool) : forwardSignedRootCount (endpointCoefficientRow r n x) n
      (Icc 0 (Real.tanh a)) ≤ δ*T := le_of_not_gt fun h => hshallow ⟨n,hn,r,h⟩
  have h₁ : forwardSignedRootCount x n (Icc 0 (Real.tanh a)) ≤ δ*T := hh false
  have h₂ := hh true
  rw [reverse_initial_count] at h₂
  let A := Icc (1 - T^(3:ℝ)/(2:ℝ)^b) 1
  have hsub : Icc (Real.tanh e) 1 ⊆ A := by
    simpa only [A,Real.rpow_ofNat] using hcover
  have he (r σ : Bool) :
      (realRootCount (kacPolynomial (fun j =>
        (rowSign σ)^j * endpointCoefficientRow r n x j) n) A : ℝ) ≤ δ*T :=
    le_of_not_gt fun h => hedge ⟨n,hn,r,σ,h⟩
  have hi : forwardSignedRootCount x n (Icc (Real.tanh e) 1) ≤ δ*T + δ*T := by
    apply (forwardSignedRootCount_mono x n hsub).trans
    rw [forwardSignedRootCount_rowSign_sum]
    exact add_le_add (he false false) (he false true)
  have ho : reversedSignedRootCount x n (Icc (Real.tanh e) 1) ≤ δ*T + δ*T := by
    apply (reversedSignedRootCount_mono x n hsub).trans
    rw [reversedSignedRootCount_eq_sum_rowSigns]
    exact add_le_add (he true false) (he true true)
  have h₃ : |signedPolynomialWindowCount x n a e - (1/π)*T| ≤ δ*T :=
    le_of_not_gt fun h => hcentral ⟨n,hn,Or.inl h⟩
  have h₄ : signedPolynomialWindowCount (reverseCoefficientPrefix n x) n a e ≤ (d+δ)*T :=
    le_of_not_gt fun h => hcentral ⟨n,hn,Or.inr h⟩
  rw [signedPolynomialWindowCount_reverse] at h₄
  obtain ⟨hlo,hhi⟩ := dyadicLogScale_degree_bounds hn
  have ht' : 0 < T := zero_lt_one.trans ht
  have hlog : 0 < Real.log (n:ℝ) := ht'.trans_le hlo
  have hbudget := (div_le_iff₀ hδ).mp hl
  have hμ : 0 < 1/π := by positivity
  have hd := hμ.trans d_gt_mean
  rw [normalizedRootCount,normalizedRootCount,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,
    le_div_iff₀ hlog,div_le_iff₀ hlog,div_le_iff₀ hlog]
  refine ⟨⟨?_,?_⟩,?_⟩
  · linarith only [central_le_inner x n (b := e) ha,(abs_le.mp h₃).1,hbudget,
      mul_le_mul_of_nonneg_left hhi hμ.le,mul_le_mul_of_nonneg_left hlo hδ.le,mul_pos hδ ht']
  · linarith only [innerRootCount_three_part_upper x n a e,h₁,hi,(abs_le.mp h₃).2,
      mul_le_mul_of_nonneg_left hlo hμ.le,mul_le_mul_of_nonneg_left hlo hδ.le,mul_pos hδ ht']
  · linarith only [exteriorRootCount_three_part_upper x n a e,h₂,ho,h₄,
      mul_le_mul_of_nonneg_left hlo hd.le,mul_le_mul_of_nonneg_left hlo hδ.le,mul_pos hδ ht']

end KacChapterSeven
