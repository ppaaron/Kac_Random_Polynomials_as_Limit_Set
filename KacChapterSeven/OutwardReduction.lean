import KacChapterSeven.CylinderRecurrence
import KacChapterSeven.OutwardLaw
import KacChapterSeven.EndpointMargins
import KacChapterSeven.StageEvents

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet

def outP := iidCoefficientMeasure outwardLaw

theorem outP_probability : IsProbabilityMeasure outP := by
  letI := outward_heavy.1
  unfold outP
  infer_instance

def downWindow (K ε : ℝ) : Set (ℕ → ℝ) :=
  {x | ∃ n : ℕ, K ≤ n ∧ (n:ℝ) ≤ 2*K ∧
    realRootCount (kacPolynomial x n) {y | 1 < |y|} = 0 ∧
    normalizedRootCount x (Icc 0 1) n ≤ ε ∧
    normalizedRootCount x univ n ≤ 1/(2*π) + ε}

def upWindow (K c ε : ℝ) : Set (ℕ → ℝ) :=
  {x | ∃ n : ℕ, K ≤ n ∧ (n:ℝ) < 2*K ∧
    (shortGain c - ε) * Real.log K ≤ (realRootCount (kacPolynomial x n) univ : ℝ)}

/-- Finite-window probability requirement of (C.2) or (C.5), integrated
over arbitrary measurable finite-coordinate cylinder events. -/
def PositiveWindows (D : ℝ → Set (ℕ → ℝ)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (S : Finset ℕ) (B : Set (S → ℝ)), MeasurableSet B →
    ∃ᶠ K : ℝ in atTop, δ * outP.real (cylinder S B) ≤ outP.real (cylinder S B ∩ D K)

def LowerWindowEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → PositiveWindows (fun K => downWindow K ε)

def UpperWindowEstimate : Prop :=
  ∀ c : ℝ, d < c → fraction*kacRate c < 1 → ∀ ε : ℝ, 0 < ε →
    PositiveWindows (fun K => upWindow K c ε)

theorem lower_recurrence (h : LowerWindowEstimate) {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ x ∂outP, ∃ᶠ n in atTop, normalizedRootCount x univ n < 1/(2*π)+ε := by
  letI := outP_probability
  let E := fun n => {x | normalizedRootCount x univ n < 1/(2*π)+ε}
  apply cylinder_recurrence (E := E) (fun n =>
    measurableSet_lt (measurable_normalizedRootCount_univ n) measurable_const)
  obtain ⟨δ,hδ,hp⟩ := h (ε/2) (by positivity)
  refine ⟨δ,hδ,fun S B hm N => ?_⟩
  obtain ⟨K,hK,hh⟩ := frequently_atTop.mp (hp S B hm) N
  refine ⟨downWindow K (ε/2),?_,hh⟩
  rintro x ⟨n,hn,_,_,_,hx⟩
  exact ⟨n,Nat.cast_le.mp (hK.trans hn),by unfold E; simp only [mem_setOf_eq]; linarith⟩

theorem upper_recurrence (h : UpperWindowEstimate) :
    ∀ᵐ x ∂outP, ∃ᶠ n in atTop, 1/π+d+1/10^8 < normalizedRootCount x univ n := by
  letI := outP_probability
  let a := 1/π+d+1/10^8
  have ha : 0 < a := by unfold a; linarith [d_gt_mean, mean_bounds.1]
  let E := fun n => {x | a < normalizedRootCount x univ n}
  apply cylinder_recurrence (E := E) (fun n =>
    measurableSet_lt measurable_const (measurable_normalizedRootCount_univ n))
  obtain ⟨c,hc,hr,hg⟩ := outward_gain_exists
  let ε := (shortGain c-a)/2
  have he : 0 < ε := half_pos (sub_pos.mpr hg)
  obtain ⟨δ,hδ,hp⟩ := h c hc hr ε he
  refine ⟨δ,hδ,fun S B hm N => ?_⟩
  have ht := Real.tendsto_log_atTop.eventually (eventually_gt_atTop (a * Real.log 2 / ε))
  obtain ⟨K,hh,hK,hK',hl⟩ := ((hp S B hm).and_eventually
    ((eventually_ge_atTop (N:ℝ)).and ((eventually_gt_atTop (1:ℝ)).and ht))).exists
  refine ⟨upWindow K c ε,?_,hh⟩
  rintro x ⟨n,hn,hn',hx⟩
  refine ⟨n,Nat.cast_le.mp (hK.trans hn),?_⟩
  change a < (realRootCount (kacPolynomial x n) univ : ℝ) / Real.log n
  rw [lt_div_iff₀ (Real.log_pos (hK'.trans_le hn))]
  have hlog := Real.log_le_log (zero_lt_one.trans (hK'.trans_le hn)) hn'.le
  rw [Real.log_mul (by norm_num) (by linarith)] at hlog
  have hc' : shortGain c - ε = a + ε := by unfold ε; ring
  rw [hc'] at hx
  linarith only [mul_le_mul_of_nonneg_left hlog ha.le, (div_lt_iff₀ he).mp hl, hx]

theorem example_one_of_windows (h₁ : LowerWindowEstimate) (h₂ : UpperWindowEstimate) :
    ExampleOne := by
  have hall := ae_all_iff.mpr (fun k : ℕ => lower_recurrence h₁ (budget_pos k))
  refine ⟨outward_heavy,?_⟩
  filter_upwards [hall, upper_recurrence h₂] with x hx hy
  intro ε hε
  obtain ⟨k,hk⟩ := (budget_summable.tendsto_atTop_zero.eventually (eventually_lt_nhds hε)).exists
  exact ⟨(hx k).mono (fun n hn => by linarith),hy.mono (fun n hn => by linarith)⟩

end KacChapterSeven
