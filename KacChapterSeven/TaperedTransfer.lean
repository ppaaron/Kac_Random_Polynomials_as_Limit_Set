import KacChapterSeven.DeepTaper

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem negative_of_zones {R D : ℕ} (hc : TaperedZone (coreInterval R D) (1/(2*π)))
    (he : TaperedZone (lastInterval D) 0) : NegativeHalfEstimate := by
  apply negative_of_tapered
  apply taper_of_deep (R := R)
  intro ε hε δ hδ
  filter_upwards [hc _ (half_pos hε) _ (half_pos hδ),
    he _ (half_pos hε) _ (half_pos hδ)] with n hn ht
  intro ν _ hv β hb
  specialize hn ν hv β hb
  specialize ht ν hv β hb
  apply le_trans _ ((measureReal_union_le _ _).trans ((add_le_add hn ht).trans_eq (by ring)))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx
  let P := kacPolynomial (tiltedPath n β x) n
  have h := Nat.cast_le (α:=ℝ) |>.mpr
    (realRootCount_Icc_split_le P (Real.tanh (startSite R n)) (Real.tanh (endSite D n)) 1)
  rw [Nat.cast_add] at h
  change _ < (realRootCount P (deepInterval R n):ℝ) at hx
  simp only [mem_union,mem_setOf_eq,coreInterval,lastInterval]
  unfold deepInterval at hx
  by_contra! HH
  linarith only [h,hx,HH.1,HH.2]

def CoupledZone (P : ℕ) (B : ℕ → Set ℝ) (t : ℝ) :=
  ∀ ε > (0:ℝ), ∀ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∃ F : Set Path, gaussianCoefficientMeasure.real F ≤ δ ∧
      ∀ g ∉ F, ∀ x : Path, SignedIntervals n (2*logHorizon n ^ basePower P)
        (2*((logHorizon n ^ P)⁻¹)) x g →
        ∀ β : ℝ, |β| ≤ 1 →
          (realRootCount (kacPolynomial (tiltedPath n β x) n) (B n):ℝ) ≤ (t+ε)*Real.log n

theorem tapered_zone_of_gaussian {P : ℕ} {B : ℕ → Set ℝ} {t : ℝ}
    (hb : ∀ n, IsCompact (B n)) (h : CoupledZone P B t) : TaperedZone B t := by
  intro ε hε δ hδ
  filter_upwards [h ε hε _ (half_pos hδ),signed_triangular_control P,
    pathLoss_limit.eventually (ge_mem_nhds (by positivity : 0 < δ/4))] with n hn hc ht
  intro ν _ hν β hβ
  obtain ⟨F,hF,hG⟩ := hn
  obtain ⟨Q,hQ,hq⟩ := hc _ hν
  letI := hQ.1
  have hx : MeasurePreserving Prod.fst Q (iidCoefficientMeasure ν) := ⟨measurable_fst,hQ.2.1⟩
  have hg : MeasurePreserving Prod.snd Q gaussianCoefficientMeasure := ⟨measurable_snd,hQ.2.2⟩
  let A := {x : Path | (t+ε)*Real.log n <
    (realRootCount (kacPolynomial (tiltedPath n β x) n) (B n):ℝ)}
  have hm : MeasurableSet A := measurableSet_lt measurable_const
    ((Measurable.of_discrete (f := fun k : ℕ => (k:ℝ))).comp
      ((measurable_realRootCount_kacPolynomial_of_isCompact _ (hb n)).comp
        (measurable_tiltedPath n β)))
  rw [← hx.measureReal_preimage hm.nullMeasurableSet]
  have he := (measureReal_preimage_le_of_preserving hg F).trans hF
  apply le_trans _ ((measureReal_union_le _ _).trans ((add_le_add hq he).trans (by linarith)))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro z hz
  by_cases hbad : z.2 ∈ F
  · exact Or.inr hbad
  exact Or.inl fun hctrl => (hG _ hbad z.1 hctrl β hβ).not_gt hz

end KacChapterSeven
