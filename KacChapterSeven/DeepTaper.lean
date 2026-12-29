import KacChapterSeven.TaperedBody

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem selected_tapered_scale {k n : ℕ} {x : Path} (hk : 1 ≤ offsetSD k)
    (hn : 0 < n) (hx : x ∈ safeBefore k n) (hz : x 0 ≠ 0) (D : Set ℝ) :
    realRootCount (kacPolynomial (tapered n x) n) D =
      realRootCount (kacPolynomial (tiltedPath n (offsetBias k/offsetSD k) (offsetPath k x)) n) D := by
  have hs : offsetSD k ≠ 0 := by linarith
  apply scaled_root_count (by rw [tapered_zero]; exact hz) hs
  intro j hj
  rcases hj.eq_or_lt with rfl|h
  · simp [tiltedPath,tapered,div_self (Nat.cast_ne_zero.mpr hn.ne' : (j:ℝ) ≠ 0)]
  · have he : x j = offsetSD k * (offsetPath k x j + offsetBias k / offsetSD k) := by
      rw [mul_add,mul_div_cancel₀ _ hs]
      exact safe_offset_eq hk hx h
    unfold tiltedPath tapered
    rw [he]
    ring

def TaperedZone (B : ℕ → Set ℝ) (t : ℝ) := ∀ ε > (0:ℝ), ∀ δ > (0:ℝ),
  ∀ᶠ n : ℕ in atTop, ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
    BoundedUnit (logHorizon n) ν → ∀ β : ℝ, |β| ≤ 1 →
      (iidCoefficientMeasure ν).real {x |
        (t+ε)*Real.log n < (realRootCount (kacPolynomial (tiltedPath n β x) n) (B n):ℝ)} ≤ δ

def deepInterval (R n : ℕ) := Icc (Real.tanh (startSite R n)) 1
def coreInterval (R D n : ℕ) := Icc (Real.tanh (startSite R n)) (Real.tanh (endSite D n))
def lastInterval (D n : ℕ) := Icc (Real.tanh (endSite D n)) 1

theorem taper_of_deep {R : ℕ} (h : TaperedZone (deepInterval R) (1/(2*π))) :
    TaperedEstimate := by
  letI := outP_probability
  intro ε hε δ hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h _ (half_pos hε) _ (half_pos hδ))
  filter_upwards [tapered_body R (half_pos hε) (half_pos hδ),offsetSD_large,
    offset_bounded,offset_bias_small,height_tendsto.eventually (eventually_ge_atTop (N:ℝ))]
    with k hk hs hb hβ hK
  intro n hn
  let β := offsetBias k / offsetSD k
  have hu : |β| ≤ 1 := by
    unfold β
    rw [abs_div,abs_of_pos (zero_lt_one.trans_le hs)]
    exact (div_le_one (zero_lt_one.trans_le hs)).mpr (hβ.trans hs)
  have htail := hN n (Nat.cast_le.mp (hK.trans hn)) _ (hb n hn) _ hu
  let A := {x : Path | x ∈ safeBefore k n ∧ ε/2 * Real.log n <
    (realRootCount (kacPolynomial (tapered n x) n) (Icc 0 (Real.tanh (startSite R n))):ℝ)}
  let B := {x : Path | (1/(2*π)+ε/2)*Real.log n <
    (realRootCount (kacPolynomial (tiltedPath n β x) n) (deepInterval R n):ℝ)}
  have hm : MeasurableSet B := measurableSet_lt measurable_const
    ((Measurable.of_discrete (f := fun k : ℕ => (k:ℝ))).comp
      ((measurable_realRootCount_kacPolynomial_of_isCompact _ isCompact_Icc).comp
        (measurable_tiltedPath n β)))
  have hzero : ∀ᵐ x ∂outP, x 0 ≠ 0 :=
    (out_eval 0).quasiMeasurePreserving.ae (show ∀ᵐ x ∂outwardLaw, x ≠ 0 by
      rw [ae_iff]; simpa using outward_heavy.2.1 (measure_singleton (0:ℝ)))
  have ht : taperBad ε k n ≤ᵐ[outP] ((A ∪ offsetPath k ⁻¹' B) : Set Path) := by
    filter_upwards [hzero] with x hz
    rintro ⟨hx,hx'⟩
    let P := kacPolynomial (tapered n x) n
    have ha := Nat.cast_le (α:=ℝ) |>.mpr
      (realRootCount_Icc_split_le P 0 (Real.tanh (startSite R n)) 1)
    rw [Nat.cast_add] at ha
    have he := selected_tapered_scale hs (Nat.cast_pos.mp ((height_pos _).trans_le hn)) hx hz
      (deepInterval R n)
    by_cases hv : ε/2 * Real.log n < (realRootCount P (Icc 0 (Real.tanh (startSite R n))):ℝ)
    · exact Or.inl ⟨hx,hv⟩
    · right
      change (1/(2*π)+ε/2)*Real.log n < (realRootCount (kacPolynomial
        (tiltedPath n (offsetBias k / offsetSD k) (offsetPath k x)) n) (deepInterval R n):ℝ)
      rw [← he]
      unfold deepInterval
      change _ < (realRootCount P (Icc 0 1):ℝ) at hx'
      linarith only [hx',hv,ha]
  apply le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ht))
  apply (measureReal_union_le _ _).trans
  rw [(offset_preserving _).measureReal_preimage hm.nullMeasurableSet]
  exact (add_le_add (hk _ hn) htail).trans_eq (by ring)

end KacChapterSeven
