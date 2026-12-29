import KacLimitSet2611.GaussianGridMoment
import KacLimitSet2611.GaussianUniformSignChange

/-! On separated rectangles the product moment is the limit of intensity Riemann sums. -/

open MeasureTheory Filter Set
open scoped Topology BigOperators

namespace KacLimitSet2611

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem gaussianGridCellChangeEvent_eq_simultaneous (a b : ι → ℝ) (m : ℕ)
    (j : ι → Fin (m+1)) :
    gaussianGridCellChangeEvent a b m j = gaussianSimultaneousSignChange
      (fun i => gaussianGridPoint (a i) (b i) m (j i).val)
      (fun i => gaussianGridStep (a i) (b i) m) := by
  ext ω
  change (∀ i, gaussianRegularProcess (gaussianGridPoint (a i) (b i) m (j i).val) ω *
    gaussianRegularProcess (gaussianGridPoint (a i) (b i) m ((j i).val+1)) ω < 0) ↔
    ∀ i, gaussianRegularProcess (gaussianGridPoint (a i) (b i) m (j i).val) ω *
      gaussianRegularProcess
        (gaussianGridPoint (a i) (b i) m (j i).val + gaussianGridStep (a i) (b i) m) ω < 0
  apply forall_congr'
  intro i
  rw [← gaussianGridPoint_succ_sub (a i) (b i) m (j i).val, add_sub_cancel]

theorem tendsto_gaussianGrid_intensity_riemann_sum (a b : ι → ℝ) (L : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i) (hb : ∀ i, b i ≤ L)
    (hsep : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j)))) :
    Tendsto (fun m => ∑ j : ι → Fin (m+1), (∏ i, gaussianGridStep (a i) (b i) m) *
        gaussianSignChangeIntensity (fun i => gaussianGridPoint (a i) (b i) m (j i).val))
      atTop (𝓝 (∫ ω, ∏ i, (gaussianIntervalZeroCount (a i) (b i) ω : ℝ) ∂gaussianCoefficientMeasure)) := by
  let K := univ.pi (fun i => Icc (a i) (b i))
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hinj : ∀ u ∈ K, Function.Injective u := by
    intro u hu i j he
    apply Classical.byContradiction
    intro hij
    have hk : ∀ i, u i ∈ Icc (a i) (b i) := mem_univ_pi.mp hu
    exact Set.disjoint_left.mp (hsep hij) (hk i) (he.symm ▸ hk j)
  let Δ (m : ℕ) (i : ι) := gaussianGridStep (a i) (b i) m
  let tag (m : ℕ) (j : ι → Fin (m+1)) (i : ι) := gaussianGridPoint (a i) (b i) m (j i).val
  have htag (m : ℕ) (j : ι → Fin (m+1)) : tag m j ∈ K := by
    apply mem_univ_pi.mpr
    intro i
    have hm := gaussianGridPoint_mono (hab i).le m
    exact ⟨by simpa only [gaussianGridPoint_zero] using hm (Nat.zero_le (j i).val),
      by simpa only [gaussianGridPoint_last] using hm (j i).isLt.le⟩
  have hpos (m : ℕ) (i : ι) : 0 < Δ m i :=
    div_pos (sub_pos.mpr (hab i)) (by positivity)
  have hΔ : Tendsto Δ atTop (𝓝[{h : ι → ℝ | ∀ i, 0 < h i}] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mpr
      (fun i => tendsto_gaussianGridStep (a i) (b i)), Eventually.of_forall hpos⟩
  let w (m : ℕ) := ∏ i, Δ m i
  let V := ∏ i, (b i-a i)
  have hV : 0 < V := Finset.prod_pos (fun i _ => sub_pos.mpr (hab i))
  have hw (m : ℕ) : 0 ≤ w m := Finset.prod_nonneg (fun i _ => (hpos m i).le)
  have hweights (m : ℕ) : (∑ _ : ι → Fin (m+1), w m) = V := by
    change (∑ _ : ι → Fin (m+1), ∏ i, Δ m i) = _
    rw [← Fintype.prod_sum (fun i (_ : Fin (m+1)) => Δ m i)]
    apply Finset.prod_congr rfl
    intro i _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [Δ,gaussianGridStep]
    rw [Nat.cast_add,Nat.cast_one, ← mul_div_assoc,
      mul_div_cancel_left₀ _ (by positivity : (m : ℝ)+1 ≠ 0)]
  let P (m : ℕ) := ∑ j : ι → Fin (m+1), gaussianCoefficientMeasure.real (gaussianGridCellChangeEvent a b m j)
  let R (m : ℕ) := ∑ j : ι → Fin (m+1), w m * gaussianSignChangeIntensity (tag m j)
  have hP := tendsto_gaussianGrid_joint_probability_sum a b L ha hab hb
  have he (m : ℕ) (j : ι → Fin (m+1)) :
      gaussianCoefficientMeasure.real (gaussianGridCellChangeEvent a b m j) =
        w m * gaussianScaledSignProbability (tag m j) (Δ m) := by
    rw [gaussianGridCellChangeEvent_eq_simultaneous]
    exact (gaussianScaledSignProbability_mul_steps (tag m j) (Δ m) (hpos m)).symm
  have hdiff : Tendsto (fun m => R m - P m) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero, Real.norm_eq_abs]
    apply tendsto_order.mpr
    refine ⟨fun c hc => Eventually.of_forall (fun _ => hc.trans_le (abs_nonneg _)), ?_⟩
    intro ε hε
    let δ := ε/(2*V)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hu := hΔ.eventually (eventually_uniform_gaussianScaledSignProbability hK hinj hδ)
    filter_upwards [hu] with m hm
    calc
      |R m - P m| =
          |∑ j : ι → Fin (m+1), w m *
            (gaussianSignChangeIntensity (tag m j) - gaussianScaledSignProbability (tag m j) (Δ m))| := by
        simp only [R, P, he, mul_sub, Finset.sum_sub_distrib]
      _ ≤ ∑ j : ι → Fin (m+1), w m *
          |gaussianSignChangeIntensity (tag m j) - gaussianScaledSignProbability (tag m j) (Δ m)| := by
        simpa only [abs_mul, abs_of_nonneg (hw m)] using Finset.abs_sum_le_sum_abs
          (fun j : ι → Fin (m+1) => w m * (gaussianSignChangeIntensity (tag m j) -
            gaussianScaledSignProbability (tag m j) (Δ m))) Finset.univ
      _ ≤ ∑ _ : ι → Fin (m+1), w m * δ := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (hm _ (htag m j)).le (hw m)
      _ = V*δ := by rw [← Finset.sum_mul, hweights]
      _ < ε := by
        have hh : V*δ = ε/2 := by dsimp [δ]; field_simp [hV.ne']
        rw [hh]
        exact half_lt_self hε
  simpa only [sub_add_cancel,zero_add,R,w,Δ,tag,P] using hdiff.add hP

end KacLimitSet2611
