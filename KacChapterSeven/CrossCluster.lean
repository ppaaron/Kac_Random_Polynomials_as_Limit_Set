import KacChapterSeven.DeepLayers

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def earlyCross (b : Path) (k N : ℕ) (H σ : ℝ) :=
  signEvent (fun i (w : MarkTable) => clusterPrefix b k (w i)) N H σ

def laterMark (k N : ℕ) := {w : MarkTable | ∃ j < N, ∃ i ≥ firstLayer (k+1), ((w j).2 i).1 ≠ 0}

theorem earlyCross_prob {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (k N : ℕ) {H σ : ℝ} (hH : 0 < H) (hσ : |σ| = 1) :
    (tableLaw m).real (earlyCross b k N H σ) ≤ N * sd m b k ^ 2 / H^2 := by
  have hm := all_scales hp (by linarith)
  letI := marks_prob hm
  letI : IsProbabilityMeasure (markSpaceLaw m) :=
    inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (marks m)))
  let Ω := ℕ → MarkSpace
  let P := Measure.infinitePi (fun _ : ℕ => markSpaceLaw m)
  let X (j : ℕ) (x : Ω) := clusterPrefix b k (x j)
  have hmX (j : ℕ) : Measurable (X j) :=
    (measurable_clusterPrefix b k).comp (measurable_pi_apply _)
  have hi : iIndepFun X P := iIndepFun_infinitePi (P := fun _ : ℕ => markSpaceLaw m)
    (X := fun _ => clusterPrefix b k) fun _ => measurable_clusterPrefix _ _
  have he (i : ℕ) : MeasurePreserving (fun w : Ω => w i) P (markSpaceLaw m) :=
    measurePreserving_eval_infinitePi _ _
  obtain ⟨h2,hmean,hsq⟩ := clusterPrefix_moments hp hL k
  have hX2 (i : ℕ) : MemLp (X i) 2 P := h2.comp_measurePreserving (he i)
  have hlaw (i : ℕ) : HasLaw (fun w : Ω => w i) (markSpaceLaw m) P :=
    ⟨(he i).measurable.aemeasurable,(he i).map_eq⟩
  have hX0 (i : ℕ) : (∫ w, X i w ∂P) = 0 :=
    ((hlaw i).integral_comp (measurable_clusterPrefix b k).aestronglyMeasurable).trans hmean
  have hXs (i : ℕ) : (∫ w, X i w ^ 2 ∂P) = sd m b k ^ 2 :=
    ((hlaw i).integral_comp ((measurable_clusterPrefix b k).pow_const 2).aestronglyMeasurable).trans hsq
  have hCross := signed_prefix_energy hmX hi hX2 hX0 hH.le hσ N
  have hTotal : (∑ i ∈ Finset.range N, ∫ w, X i w ^ 2 ∂P) = N * sd m b k ^ 2 := by
    rw [Finset.sum_congr rfl (g := fun _ => sd m b k ^ 2) (fun i _ => hXs i),
      Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hCross' := hCross.trans_eq hTotal
  exact (le_div_iff₀ (by positivity)).mpr hCross'

theorem laterMark_prob {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (k N : ℕ) :
    (tableLaw m).real (laterMark k N) ≤ N * (2 / m (firstLayer (k+1))) := by
  have hm := all_scales hp (by linarith)
  letI := marks_prob hm
  letI : IsProbabilityMeasure (markSpaceLaw m) :=
    inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (marks m)))
  let Ω := ℕ → MarkSpace
  let P := Measure.infinitePi (fun _ : ℕ => markSpaceLaw m)
  have he (i : ℕ) : MeasurePreserving (fun w : Ω => w i) P (markSpaceLaw m) :=
    measurePreserving_eval_infinitePi _ _
  let D := {x : MarkPath | ∃ i ≥ firstLayer (k+1), (x i).1 ≠ 0}
  let A (j : Fin N) := (fun w : Ω => (w j.val).2) ⁻¹' D
  have hD : (marks m).real D ≤ 2 / m (firstLayer (k+1)) := by
    have hm' := hm (firstLayer (k+1))
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (by norm_num) (by linarith))
      (mark_tail_count hp hL _)
  have hA (j : Fin N) : P.real (A j) ≤ 2 / m (firstLayer (k+1)) :=
    (measureReal_preimage_le_of_preserving
      ((measurePreserving_snd (μ := gaussianReal 0 1) (ν := marks m)).comp (he j.val)) D).trans hD
  have hs : laterMark k N ⊆ ⋃ j, A j := by
    rintro w ⟨j,hj,hw⟩
    exact mem_iUnion.mpr ⟨⟨j,hj⟩,hw⟩
  apply (measureReal_mono hs (measure_ne_top P _)).trans
  apply (measureReal_iUnion_fintype_le A).trans
  apply (Finset.sum_le_sum (s := Finset.univ) fun j _ => hA j).trans
  simp

theorem horizon_bound {m : Path} (hm : ∀ i, 2 ≤ m i) (k i : ℕ) :
    (horizon m k i:ℝ) ≤ 2*m i * Real.exp (width k) := by
  have ha : 1 ≤ m i := by linarith [hm i]
  have hh := one_le_mul_of_one_le_of_one_le ha (Real.one_le_exp (width_pos k).le)
  unfold horizon
  linarith only [hh,Nat.ceil_lt_add_one (zero_le_one.trans hh)]

theorem deep_positive {L : ℝ} {m b : Path} (hp : InwardParameters L m b) (hL : 10^12 ≤ L)
    {k i : ℕ} (hi : i ∈ deep k) : 1 ≤ layerLevel L b i := by
  have hm := all_scales hp (by linarith)
  have hu := (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_two.trans (hm i)) (one_le_pow₀ (sd_large hm b k)))
    (Real.one_le_exp (by have := width_pos k; positivity))).trans (deep_level hp hL hi)
  have hn : 0 ≤ layerLevel L b i := by unfold layerLevel; positivity
  nlinarith only [hn,hu]

theorem early_deep {m b : Path} {L σ : ℝ} (hp : InwardParameters L m b)
    (hL : 10^12 ≤ L) {k i : ℕ} (hi : i ∈ deep k) (hσ : |σ| = 1) :
    (tableLaw m).real (earlyCross b k (horizon m k i) (layerLevel L b i / 10) σ) ≤
      200 * Real.exp (-(9*width k)) := by
  have h := deep_positive hp hL hi
  have hm := all_scales hp (by linarith)
  apply (earlyCross_prob hp (by linarith) k _ (by positivity) hσ).trans
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right (horizon_bound hm k i) (sq_nonneg _)).trans
  rw [div_pow,mul_div_assoc']
  apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (deep_level hp hL hi) (show 0 ≤ 200*Real.exp (-(9*width k)) by positivity)) (by norm_num))
  apply le_of_eq
  nth_rw 1 [show width k = -(9*width k) + 10*width k by ring]
  rw [Real.exp_add]
  ring

theorem later_deep {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) {k i : ℕ} (hi : i ∈ deep k) :
    (tableLaw m).real (laterMark k (horizon m k i)) ≤
      4 * Real.exp (-(9*width k)) := by
  have hm := all_scales hp (by linarith)
  have ha : 0 < m i := by linarith [hm i]
  have hb : 0 < m (firstLayer (k+1)) := by linarith [hm (firstLayer (k+1))]
  apply (laterMark_prob hp hL k _).trans
  rw [← mul_div_assoc,div_le_iff₀ hb]
  apply (mul_le_mul_of_nonneg_right (horizon_bound hm k i) (by norm_num)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (deep_upper_scale hp hL hi)
    (show 0 ≤ 4 * Real.exp (-(9*width k)) by positivity))
  have he : Real.exp (width k) ≤ Real.exp (-(9*width k)) * Real.exp (4*L*width k) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith only [hL,width_pos k]
  linarith only [mul_le_mul_of_nonneg_left he ha.le]

end KacChapterSeven
