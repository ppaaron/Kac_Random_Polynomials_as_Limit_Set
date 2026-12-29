import KacChapterSeven.EarlyPrefix

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem preserved_bound {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {Q : Measure X} [IsFiniteMeasure Q]
    {f : Ω → X} (h : MeasurePreserving f P Q) (s : Set X) :
    P.real (f ⁻¹' s) ≤ Q.real s :=
  ENNReal.toReal_mono (measure_ne_top _ _) (h.measure_preimage_le s)

def earlyCap (L H : ℝ) (n k : ℕ) := 2*leftWeight L H k*(rowExponent 6 n+1)

def earlyOk (m b : Path) (L H : ℝ) (n : ℕ) (W : ℕ → MarkTable) :=
  ∀ k ≤ n, ∀ t ≤ n, t ≤ leftCut L H k → ∀ σ : ℝ, |σ| = 1 →
    |∑ j ∈ Finset.range t, σ^j * gapVar m b k (W k j)| ≤ earlyCap L H n k

theorem early_cap_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m b : Path} {L H : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hH : 0 ≤ H) {n : ℕ} (hn : 3 ≤ n)
    (W : Ω → ℕ → MarkTable) (hw : ∀ k, MeasurePreserving (fun z => W z k) P (tableLaw m)) :
    P.real {z | ¬earlyOk m b L H n (W z)} ≤ (n:ℝ)^(-6:ℝ) := by
  letI := table_probability (all_scales hp (by linarith))
  let E := fun (k t : ℕ) (σ : ℝ) => {z : Ω | t ≤ leftCut L H k ∧
    earlyCap L H n k ≤ |∑ j ∈ Finset.range t, σ^j * gapVar m b k (W z k j)|}
  have h (k : ℕ) (_ : k ≤ n) (t : ℕ) (_ : t ≤ n) (σ : ℝ) (hσ : |σ| = 1) :
      P.real (E k t σ) ≤ 2 * Real.exp (-rowExponent 6 n) := by
    by_cases ht : t ≤ leftCut L H k
    · refine (measureReal_mono ?_).trans ((preserved_bound (hw k) _).trans
        (early_prefix_bound hp hL hH ht hσ _))
      exact fun z hz => hz.2
    · simp [E,ht]
      positivity
  refine (measureReal_mono ?_).trans (row_union hn 6 E h)
  intro z hz
  simp only [mem_setOf_eq,earlyOk] at hz
  push Not at hz
  obtain ⟨k,hk,t,ht,ht',σ,hσ,he⟩ := hz
  exact ⟨k,hk,t,ht,σ,hσ,ht',he.le⟩

def cleanSplice (m b : Path) (L H : ℝ) (P n : ℕ) (z : GapWorld) :=
  earlyOk m b L H n (fun _ => gapSplice L H n z) ∧
  earlyOk m b L H n (fun k => (z.1 k).2) ∧
  ∀ k < n, (z.1 k) ∉ missGap m b L P n k

theorem GapEnvironment.cleanTail {m b : Path} {L H : ℝ} {P n : ℕ} {R : ℕ → Measure GapSample}
    (h : GapEnvironment m b L P n R) (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hH : 0 ≤ H) (hn : 3 ≤ n) :
    (gapExperiment m R).real {z | ¬cleanSplice m b L H P n z} ≤ 14*(n:ℝ)^(-5:ℝ) := by
  have hm := all_scales hp (by linarith)
  letI := h.world hm
  letI := h.prob
  letI := table_probability hm
  have h1 := early_cap_tail hp hL hH hn (fun z _ => gapSplice L H n z) (fun _ => h.splice hm H)
  have hw (k : ℕ) : MeasurePreserving (fun z : GapWorld => z.1 k) (gapExperiment m R) (R k) :=
    (measurePreserving_eval_infinitePi R k).comp (measurePreserving_fst (ν:=tableLaw m))
  have h2 := early_cap_tail hp hL hH hn (fun z : GapWorld => fun k => (z.1 k).2)
    (fun k => (h.table k).comp (hw k))
  let E := fun k => (fun z : GapWorld => z.1 k) ⁻¹' missGap m b L P n k
  have hx : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have ht (k : ℕ) : (gapExperiment m R).real (E k) ≤ 12*(n:ℝ)^(-6:ℝ) :=
    ((preserved_bound (hw k) _).trans (h.error k)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith)
        (by linarith) (by norm_num)) (by norm_num))
  have h3 := (measureReal_biUnion_finset_le (μ:=gapExperiment m R) (Finset.range n) E).trans
    (Finset.sum_le_card_nsmul _ _ _ (fun k _ => ht k))
  rw [Finset.card_range,nsmul_eq_mul] at h3
  have h4 := (measureReal_union_le _ _).trans (add_le_add
    ((measureReal_union_le _ _).trans (add_le_add h1 h2)) h3)
  refine (measureReal_mono ?_).trans (h4.trans ?_)
  · intro z hz
    by_contra hc
    simp only [mem_union,mem_iUnion,not_or,mem_setOf_eq,not_not] at hc
    exact hz ⟨hc.1.1,hc.1.2,fun k hk hh => hc.2 ⟨k,Finset.mem_range.mpr hk,hh⟩⟩
  rw [show (-6:ℝ) = -5-1 by norm_num,Real.rpow_sub_one (by positivity : (n:ℝ) ≠ 0)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ (n:ℝ)^(-5:ℝ) by positivity)]

end KacChapterSeven
