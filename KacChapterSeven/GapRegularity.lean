import KacChapterSeven.GapEnvelopes
import KacChapterSeven.TruncatedTable

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def RawBound (n : ℕ) (z : GapWorld) :=
  ∀ k < n, ∀ s : Bool, ∀ i : ℕ, |rawGap (k,s) z i| ≤ (n:ℝ)^10*((i:ℝ)+1)

theorem raw_bound_tail :
    ∀ᶠ n : ℕ in atTop, ∀ {m b : Path} {L : ℝ} {P : ℕ} {R : ℕ → Measure GapSample},
    GapEnvironment m b L P n R → (∀ i, 2 ≤ m i) →
    (gapExperiment m R).real {z | ¬RawBound n z} ≤ (n:ℝ)^(-5:ℝ) := by
  filter_upwards [rawEnvelope_tail,eventually_gt_atTop 0] with n hn h0 m b L P R h hm
  letI := h.world hm
  let E := fun k => (rawGap (k,true)) ⁻¹' rawEnvelope n
  have he : {z | ¬RawBound n z} ⊆ ⋃ k ∈ Finset.range n, E k := by
    intro z hz
    by_contra ht
    apply hz
    intro k hk s i
    by_contra! hx
    apply ht
    refine mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr hk,i,?_⟩
    simpa only [rawGap,signedKacCoefficients,abs_mul,abs_pow,gapSign_abs,one_pow,one_mul] using hx
  refine (measureReal_mono (μ:=gapExperiment m R) he (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ ((n:ℝ)^(-6:ℝ)) (fun k _ =>
      (preserved_bound (h.rawLaw hm (k,true)) _).trans hn)).trans_eq ?_))
  rw [Finset.card_range,nsmul_eq_mul,show (-6:ℝ) = -5-1 by norm_num,
    Real.rpow_sub_one (by positivity : (n:ℝ) ≠ 0)]
  field_simp

theorem tail_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {A B : Ω → Prop} {a b : ℝ} (ha : P.real {z | ¬A z} ≤ a) (hb : P.real {z | ¬B z} ≤ b) :
    P.real {z | ¬(A z ∧ B z)} ≤ a+b := by
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add ha hb))
  exact fun z hz => not_and_or.mp hz

def GapReady (m b : Path) (L H η : ℝ) (Q P n : ℕ) (z : GapWorld) :=
  GapRegular L η Q n z ∧ cleanSplice m b L H P n z ∧ RawBound n z ∧
    (∀ j ≤ n, |byDegree b (gapSplice L H n z) j| ≤ (n:ℝ)^10) ∧
    gapSplice L H n z ∉ advanceFailure m n 5

theorem gap_ready_tail {m b : Path} {L η : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hη : 0 < η) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ᶠ n : ℕ in atTop, ∀ {P : ℕ} {R : ℕ → Measure GapSample},
    GapEnvironment m b L P n R → ∀ H : ℝ, 0 ≤ H →
    (gapExperiment m R).real {z | ¬GapReady m b L H η Q P n z} ≤ (n:ℝ)^(-4:ℝ) := by
  obtain ⟨Q,hQ,ht⟩ := gap_transverse hL hη
  have hm := all_scales hp (by linarith)
  letI := table_probability hm
  letI := (inward_heavy hp hL).1
  letI : IsProbabilityMeasure (iidCoefficientMeasure (inwardLaw m b)) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => inwardLaw m b)))
  refine ⟨Q,hQ,?_⟩
  filter_upwards [ht,raw_bound_tail,coefficientMiss_tail (inward_heavy hp hL).2.2.1,
    eventually_ge_atTop 18] with n hg hr hx hn P R h H hH
  letI := h.world hm
  have h₁ : (gapExperiment m R).real {z | ¬∀ j ≤ n, |byDegree b (gapSplice L H n z) j| ≤ (n:ℝ)^10}
      ≤ (n:ℝ)^(-6:ℝ) := (preserved_bound (h.coefficients hp hL H) _).trans hx
  have h₂ : (gapExperiment m R).real {z | ¬gapSplice L H n z ∉ advanceFailure m n 5}
      ≤ (n:ℝ)^(-(5:ℝ)) := by
    simp only [not_not]
    exact (preserved_bound (h.splice hm H) _).trans (advance_bound hp hL 5 (by omega))
  have ht' := tail_pair (hg h hm) (tail_pair (h.cleanTail hp hL hH (by omega))
    (tail_pair (hr h hm) (tail_pair h₁ h₂)))
  apply ht'.trans
  have hn' : (18:ℝ) ≤ n := by exact_mod_cast hn
  have hv : (n:ℝ)^(-6:ℝ) ≤ (n:ℝ)^(-5:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have he : (n:ℝ)^(-4:ℝ) = n*(n:ℝ)^(-5:ℝ) := by
    rw [show (-4:ℝ) = -5+1 by norm_num, Real.rpow_add_one (by positivity : (n:ℝ) ≠ 0),mul_comm]
  linarith only [he,hv,mul_le_mul_of_nonneg_right hn' (show 0 ≤ (n:ℝ)^(-5:ℝ) by positivity)]

end KacChapterSeven
