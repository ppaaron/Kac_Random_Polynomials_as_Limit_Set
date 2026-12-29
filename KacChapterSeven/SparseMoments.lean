import KacChapterSeven.SparseProduct

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem series_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {S : Ω → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hm : ∀ i, Measurable (X i))
    (ht : ∀ᵐ x ∂P, Tendsto (fun n => ∑ i ∈ Finset.range n, X i x) atTop (𝓝 (S x)))
    {b : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i) (hs : Summable b)
    (hX : ∀ i, eLpNorm (X i) p P ≤ ENNReal.ofReal (b i)) :
    MemLp S p P := by
  let F (n : ℕ) := ∑ i ∈ Finset.range n, X i
  have hmF (n) : Measurable (F n) := by
    unfold F
    rw [show ∑ i ∈ Finset.range n, X i = fun x => ∑ i ∈ Finset.range n, X i x by ext; simp]
    exact Finset.measurable_sum _ (fun i _ => hm i)
  have ht' : ∀ᵐ x ∂P, Tendsto (fun n => F n x) atTop (𝓝 (S x)) := by
    simpa only [F, Finset.sum_apply] using ht
  refine ⟨(aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n => (hmF n).aemeasurable) ht').aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt ((Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n => (hmF n).aestronglyMeasurable) S ht').trans ?_)
    (ENNReal.ofReal_lt_top (r := ∑' i, b i))
  rw [ENNReal.ofReal_tsum_of_nonneg hb hs]
  apply liminf_le_of_le (by isBoundedDefault)
  intro a ha
  obtain ⟨n, hn⟩ := ha.exists
  exact hn.trans ((eLpNorm_sum_le (f := X) (fun i _ => (hm i).aestronglyMeasurable) hp).trans
    ((ENNReal.sum_le_tsum _).trans (ENNReal.tsum_le_tsum hX)))

variable {h L : ℕ → ℝ} (hp : SparseParameters h L)
include hp

theorem sparse_coord_memLp (s : ℕ) {p : ℝ≥0∞} (hz : p ≠ 0) (ht : p ≠ ∞) :
    MemLp (fun x => x s) p (sparseProduct h L) := by
  apply (memLp_norm_rpow_iff (q := p) (measurable_pi_apply s).aestronglyMeasurable hz ht).mp
  rw [ENNReal.div_self hz ht, memLp_one_iff_integrable]
  exact sparse_eval_integrable hp s (fun y => ‖y‖ ^ p.toReal) (by fun_prop)

theorem sparse_coord_bound {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (s : ℕ) :
    eLpNorm (fun x => x s) (ENNReal.ofReal p) (sparseProduct h L) ≤
      ENNReal.ofReal ((2 ^ ((p-2) * p⁻¹)) ^ s) := by
  have hz := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hl := step_L hp s
  have hh := step_h hp s
  have hpos := hh.1
  have hl' : 0 < L s := by linarith
  rw [(sparse_coord_memLp hp s hz ENNReal.ofReal_ne_top).eLpNorm_eq_integral_rpow_norm
    hz ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le,
    sparse_eval_int hp s (fun y => ‖y‖^p) (by fun_prop), layer_rpow hh hl hp0]
  apply ENNReal.ofReal_le_ofReal
  have hL : (2:ℝ)^s ≤ L s := by
    have he := (hp.1 s).2.2
    rw [pow_succ] at he
    linarith [show 0 < (2:ℝ)^s by positivity]
  have he : ((2:ℝ) ^ ((p-2)*p⁻¹))^s = (((2:ℝ)^s)^(p-2))^p⁻¹ := by
    rw [← Real.rpow_mul_natCast (by norm_num), mul_comm,
      Real.rpow_natCast_mul (by norm_num), Real.rpow_mul (by positivity)]
  rw [he]
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  exact (mul_le_of_le_one_left (by positivity) hh.2).trans
    (Real.rpow_le_rpow_of_nonpos (by positivity) hL (by linarith))

theorem sparse_sum_memLp {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    MemLp sparseSum (ENNReal.ofReal p) (sparseProduct h L) := by
  have hp0 : 0 < p := by linarith
  have he : (2:ℝ)^((p-2) * p⁻¹) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (mul_neg_of_neg_of_pos (by linarith) (by positivity))
  exact series_memLp (ENNReal.one_le_ofReal.mpr hp1)
    (fun s => measurable_pi_apply s) (sparse_sum_limit hp) (fun i => by positivity)
    (summable_geometric_of_lt_one (by positivity) he) (sparse_coord_bound hp hp0 hp2)

theorem sparse_sum_integrable : Integrable sparseSum (sparseProduct h L) := by
  simpa only [ENNReal.ofReal_one, memLp_one_iff_integrable] using
    sparse_sum_memLp hp le_rfl (by norm_num : (1:ℝ) < 2)

theorem sparse_coord_norm_summable :
    Summable (fun i => ∫ x, ‖x i‖ ∂sparseProduct h L) := by
  apply (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
  intro i
  have he := sparse_coord_bound hp zero_lt_one (by norm_num) i
  rw [ENNReal.ofReal_one, (sparse_coord_memLp hp i one_ne_zero ENNReal.one_ne_top).eLpNorm_eq_integral_rpow_norm
    one_ne_zero ENNReal.one_ne_top] at he
  norm_num [Real.rpow_neg_one] at he
  rw [← ENNReal.ofReal_pow (by norm_num)] at he
  simp only [Real.norm_eq_abs]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he

theorem sparse_sum_centered : (∫ x, sparseSum x ∂sparseProduct h L) = 0 := by
  rw [show sparseSum = fun x => ∑' i, x i by rfl,
    ← integral_tsum_of_summable_integral_norm (fun i => sparse_eval_integrable hp i
      (fun y => y) measurable_id) (sparse_coord_norm_summable hp)]
  simp [sparse_mean_coord hp]

end KacChapterSeven
