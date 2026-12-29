import KacChapterSeven.LargeException

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

structure ExponentialCost {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ)
    (t C : ℝ) : Prop where
  meas : Measurable Y
  nn : ∀ z, 0 ≤ Y z
  int : Integrable (fun z => Real.exp (t*Y z)) μ
  bound : mgf Y μ t ≤ Real.exp C

theorem cost_of_sum {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {F : Ω → ℝ}
    {t C : ℝ} (ht : 0 < t) (h : Measurable F) (hn : ∀ z, 1 ≤ F z)
    (hi : Integrable F μ) (hb : (∫ z, F z ∂μ) ≤ Real.exp C) :
    ExponentialCost μ (fun z => Real.log (F z)/t) t C := by
  have he : (fun z => Real.exp (t*(Real.log (F z)/t))) = F := by
    ext z
    rw [mul_div_cancel₀ _ ht.ne',Real.exp_log (zero_lt_one.trans_le (hn z))]
  refine ⟨h.log.div_const _,fun z => div_nonneg (Real.log_nonneg (hn z)) ht.le,?_,?_⟩
  · rwa [he]
  unfold mgf
  rwa [he]

variable {Ω ι : Type}

def eventIntersection (E : ι → Set Ω) (I : Finset ι) := ⋂ i ∈ I, E i

def eventPrice (t : ℝ) (c : ι → ℝ) (E : ι → Set Ω) (I : Finset ι) :=
  (eventIntersection E I).indicator (fun _ => Real.exp (t*(∑ i ∈ I, c i)))

theorem eventPrice_nn (t : ℝ) (c : ι → ℝ) (E : ι → Set Ω) (I : Finset ι) (z : Ω) :
    0 ≤ eventPrice t c E I z :=
  indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _

theorem eventPrice_sum [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {J : Finset ι} {G : Finset (Finset ι)}
    {p c : ι → ℝ} {E : ι → Set Ω} (t : ℝ)
    (hg : G ⊆ J.powerset) (he : ∀ i ∈ J, MeasurableSet (E i)) (hp : ∀ i ∈ J, 0 ≤ p i)
    (hb : ∀ I ∈ G, μ.real (eventIntersection E I) ≤ ∏ i ∈ I, p i) :
    (∫ z, ∑ I ∈ G, eventPrice t c E I z ∂μ) ≤
      Real.exp (∑ i ∈ J, p i*Real.exp (t*c i)) := by
  have hm (I) (hi : I ∈ G) : MeasurableSet (eventIntersection E I) :=
    MeasurableSet.biInter I.countable_toSet (fun _ hh => he _ (Finset.mem_powerset.mp (hg hi) hh))
  rw [integral_finset_sum G (fun I hi => (integrable_const _).indicator (hm I hi))]
  let f (i : ι) := p i*Real.exp (t*c i)
  have hn (i) (hi : i ∈ J) : 0 ≤ f i := mul_nonneg (hp i hi) (Real.exp_pos _).le
  calc
    _ ≤ ∑ I ∈ G, ∏ i ∈ I, f i := by
      apply Finset.sum_le_sum
      intro I hi
      unfold eventPrice
      rw [integral_indicator_const _ (hm I hi),smul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (hb I hi) (Real.exp_pos _).le).trans_eq ?_
      rw [Finset.mul_sum,Real.exp_sum]
      exact (Finset.prod_mul_distrib).symm
    _ ≤ ∑ I ∈ J.powerset, ∏ i ∈ I, f i := Finset.sum_le_sum_of_subset_of_nonneg hg
      (fun _ hi _ => Finset.prod_nonneg (fun _ hh => hn _ (Finset.mem_powerset.mp hi hh)))
    _ ≤ _ := by
      rw [←Finset.prod_one_add,Real.exp_sum]
      exact Finset.prod_le_prod (fun i hi => add_nonneg zero_le_one (hn i hi)) fun i _ =>
        by rw [add_comm]; exact Real.add_one_le_exp _

end KacChapterSeven
