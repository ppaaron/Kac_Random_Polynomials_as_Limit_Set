import KacChapterSeven.StagePartition
import KacChapterSeven.LayerReduction

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet KacFiniteMomentLimitSet

theorem std_path_law {h L : Path} (hp : SparseParameters h L) (s : ℕ) :
    MeasurePreserving (fun x i => (√(Vstage h s))⁻¹ * x i)
      (iidCoefficientMeasure (stageLaw h L s)) (iidCoefficientMeasure (unitLaw h L s)) := by
  letI := stage_probability hp s
  rw [unitLaw_map]
  simp_rw [div_eq_inv_mul]
  exact ⟨measurable_pi_lambda _ fun i => (measurable_pi_apply i).const_mul _,
    Measure.infinitePi_map_pi _ (f := fun _ : ℕ => fun x => (√(Vstage h s))⁻¹ * x)
      (fun _ => by fun_prop)⟩

def dyadicBad (δ : ℝ) (b : ℕ) :=
  edgeFailure 3 δ b ∪ (shallowBad δ b ∪ centralBad δ b)

theorem unsafe_subset {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ m in atTop, unsafeDegrees (8*δ) (2^m) ⊆ lateVisit (dyadicBad δ) m := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp (stage_partition hd)
  filter_upwards [eventually_ge_atTop a] with m hm
  rintro x ⟨n,hn,hx⟩
  obtain ⟨b,hb,h₁,h₂⟩ := degree_in_window (pow_right_strictMono₀ (by norm_num : (1:ℕ) < 2)) hn
  rw [pow_succ,mul_comm] at h₂
  refine ⟨b,hb,?_⟩
  by_contra hc
  exact hx (ha b (hm.trans hb) x (fun h => hc (Or.inl h))
    (fun h => hc (Or.inr (Or.inl h))) (fun h => hc (Or.inr (Or.inr h)))
    n (Finset.mem_Ico.mpr ⟨h₁,h₂⟩))

theorem uniform_guard {h L : Path} (hp : SparseParameters h L) (s : ℕ) {η δ : ℝ} {m : ℕ}
    (hsub : unsafeDegrees (8*δ) (2^m) ⊆ lateVisit (dyadicBad δ) m)
    (he : (iidCoefficientMeasure (unitLaw h L s)).real (lateVisit (edgeFailure 3 δ) m) ≤ η/3)
    (hs : (iidCoefficientMeasure (unitLaw h L s)).real (lateVisit (shallowBad δ) m) ≤ η/3)
    (hc : (iidCoefficientMeasure (unitLaw h L s)).real (lateVisit (centralBad δ) m) ≤ η/3) :
    (iidCoefficientMeasure (stageLaw h L s)).real (unsafeDegrees (8*δ) (2^m)) ≤ η := by
  letI := stage_probability hp s
  letI := unit_probability hp s
  let E := lateVisit (edgeFailure 3 δ) m ∪
    (lateVisit (shallowBad δ) m ∪ lateVisit (centralBad δ) m)
  let F := fun (x : Path) i => (√(Vstage h s))⁻¹ * x i
  have hb : unsafeDegrees (8*δ) (2^m) ⊆ F ⁻¹' E := by
    rintro x ⟨n,hn,hx⟩
    have hbad : F x ∈ unsafeDegrees (8*δ) (2^m) := by
      refine ⟨n,hn,?_⟩
      have hv := zero_lt_one.trans_le (Vstage_lower hp s)
      have hh := normalizedRootCount_scale_coefficients x (show (√(Vstage h s))⁻¹ ≠ 0 by positivity)
      simpa only [guardTest,mem_setOf_eq,F,hh] using hx
    obtain ⟨b,hb,he'|hs'|hc'⟩ := hsub hbad
    · exact Or.inl ⟨b,hb,he'⟩
    · exact Or.inr (Or.inl ⟨b,hb,hs'⟩)
    · exact Or.inr (Or.inr ⟨b,hb,hc'⟩)
  apply (measureReal_mono hb).trans
  apply (measureReal_preimage_le_of_preserving (std_path_law hp s) E).trans
  apply (measureReal_union_le _ _).trans
  exact (add_le_add he ((measureReal_union_le _ _).trans (add_le_add hs hc))).trans_eq (by ring)

end KacChapterSeven
