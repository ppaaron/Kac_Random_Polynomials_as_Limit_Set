import Mathlib

/-! Derivatives at fixed times can be observed by measurable difference
quotients on the full product space of real-valued paths. -/
open Filter MeasureTheory Set
open scoped Topology

namespace KacLimitSet2611

private noncomputable def pathDerivativeStep (n : ℕ) : ℝ :=
  ((n:ℝ)+1)⁻¹

noncomputable def pathDerivativeValue (t : ℝ) (f : ℝ → ℝ) : ℝ :=
  limUnder atTop (fun n => (pathDerivativeStep n)⁻¹*(f (t+pathDerivativeStep n)-f t))

theorem measurable_pathDerivativeValue (t : ℝ) : Measurable (pathDerivativeValue t) := by
  unfold pathDerivativeValue
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder
  intro n
  apply Measurable.stronglyMeasurable
  exact ((measurable_pi_apply (t+pathDerivativeStep n)).sub (measurable_pi_apply t)).const_mul _

theorem pathDerivativeValue_eq_deriv {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    pathDerivativeValue t f=deriv f t := by
  have hpos (n : ℕ) : 0 < pathDerivativeStep n := inv_pos.mpr (by positivity)
  have ht : Tendsto pathDerivativeStep atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_zero.comp ?_, Eventually.of_forall (fun n => (hpos n).ne'),⟩
    exact tendsto_atTop_mono (fun n => by linarith : ∀ n : ℕ, (n:ℝ)≤(n:ℝ)+1)
      tendsto_natCast_atTop_atTop
  have h := hf.hasDerivAt.tendsto_slope_zero.comp ht
  exact (by simpa only [Function.comp_apply,smul_eq_mul] using h :
    Tendsto (fun n => (pathDerivativeStep n)⁻¹*(f (t+pathDerivativeStep n)-f t)) atTop
      (𝓝 (deriv f t))).limUnder_eq

noncomputable def pathSecondDerivativeValue (t : ℝ) (f : ℝ → ℝ) : ℝ :=
  pathDerivativeValue t (fun u => pathDerivativeValue u f)

theorem measurable_pathSecondDerivativeValue (t : ℝ) : Measurable (pathSecondDerivativeValue t) :=
  (measurable_pathDerivativeValue t).comp
    (measurable_pi_lambda _ measurable_pathDerivativeValue)

theorem pathSecondDerivativeValue_eq_deriv_deriv {f : ℝ → ℝ} {t : ℝ} (hf : Differentiable ℝ f)
    (ht : DifferentiableAt ℝ (deriv f) t) :
    pathSecondDerivativeValue t f=deriv (deriv f) t := by
  unfold pathSecondDerivativeValue
  rw [show (fun u => pathDerivativeValue u f)=deriv f from funext (fun u => pathDerivativeValue_eq_deriv (hf u)),
    pathDerivativeValue_eq_deriv ht]

private noncomputable def clampedRationalUnit (q : ℚ) : ℝ :=
  max 0 (min 1 (q:ℝ))

private theorem Icc_subset_closure_clampedRational :
    Icc (0:ℝ) 1 ⊆ closure (range clampedRationalUnit) := by
  intro x hx
  let c (t : ℝ) := max 0 (min 1 t)
  have hc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hr : Dense (range (fun q : ℚ => (q:ℝ))) := Rat.denseRange_cast
  have h := mem_closure_image (hc.continuousAt : ContinuousAt c x) (hr x)
  have he : c x=x := by unfold c; rw [min_eq_right hx.2,max_eq_right hx.1]
  rw [he] at h
  exact closure_mono (show c '' range (fun q : ℚ => (q:ℝ)) ⊆ range clampedRationalUnit by
    rintro y ⟨z,⟨q,rfl⟩,rfl⟩
    exact mem_range_self q) h

noncomputable def pathUnitDerivativesBad (B : ℝ) : Set (ℝ → ℝ) :=
  ⋃ q : ℚ, {f | B < |pathDerivativeValue (clampedRationalUnit q) f| ∨
    B < |pathSecondDerivativeValue (clampedRationalUnit q) f|}

theorem measurableSet_pathUnitDerivativesBad (B : ℝ) : MeasurableSet (pathUnitDerivativesBad B) :=
  MeasurableSet.iUnion (fun q =>
    (measurableSet_lt measurable_const (measurable_pathDerivativeValue (clampedRationalUnit q)).abs).union
      (measurableSet_lt measurable_const (measurable_pathSecondDerivativeValue (clampedRationalUnit q)).abs))

theorem pathUnitDerivativesBad_iff {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (B : ℝ) :
    f∈pathUnitDerivativesBad B ↔ ∃ t∈Icc (0:ℝ) 1,
      B < |deriv f t| ∨ B < |deriv (deriv f) t| := by
  have hd := hf.differentiable (by norm_num)
  have hD₁ := hf.deriv' (n:=2)
  have hD₂ := hD₁.deriv' (n:=1)
  have hd' := hD₁.differentiable (by norm_num)
  constructor
  · intro h
    obtain ⟨q,hq⟩ := mem_iUnion.mp h
    let t := clampedRationalUnit q
    have ht : t∈Icc (0:ℝ) 1 := by
      unfold t clampedRationalUnit
      exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
    refine ⟨t,ht,?_⟩
    change B < |pathDerivativeValue t f| ∨ B < |pathSecondDerivativeValue t f| at hq
    simpa only [pathDerivativeValue_eq_deriv (hd t),
      pathSecondDerivativeValue_eq_deriv_deriv hd (hd' t)] using hq
  · intro h
    by_contra! hn
    let K : Set ℝ := {t | |deriv f t|≤B ∧ |deriv (deriv f) t|≤B}
    have hK : IsClosed K :=
      (isClosed_le hD₁.continuous.abs continuous_const).inter
        (isClosed_le hD₂.continuous.abs continuous_const)
    have hk : range clampedRationalUnit ⊆ K := by
      rintro _ ⟨q,rfl⟩
      have h : f∉{g | B < |pathDerivativeValue (clampedRationalUnit q) g| ∨
        B < |pathSecondDerivativeValue (clampedRationalUnit q) g|} :=
        fun h' => hn (mem_iUnion.mpr ⟨q,h'⟩)
      have ha : ¬ (B < |deriv f (clampedRationalUnit q)| ∨
          B < |deriv (deriv f) (clampedRationalUnit q)|) := by
        simpa only [mem_setOf_eq,pathDerivativeValue_eq_deriv (hd _),
          pathSecondDerivativeValue_eq_deriv_deriv hd (hd' _)] using h
      exact ⟨le_of_not_gt (fun h' => ha (Or.inl h')),le_of_not_gt (fun h' => ha (Or.inr h'))⟩
    obtain ⟨t,ht,h⟩ := h
    have ht' := closure_minimal hk hK (Icc_subset_closure_clampedRational ht)
    rcases h with h | h
    · exact (not_lt_of_ge ht'.1) h
    · exact (not_lt_of_ge ht'.2) h

end KacLimitSet2611

