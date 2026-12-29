import KacChapterSeven.EndExcess

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem end_side_tail {m b : Path} {L ε D : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hε : 0 < ε) (hd : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ σ : ℝ, |σ| = 1 →
      (iidCoefficientMeasure (inwardLaw m b)).real (endExcess n σ ε) ≤ (n:ℝ)^(-D) := by
  let A := D+1
  have hA : 0 < A := by unfold A; positivity
  have hA' : -A < -D := by unfold A; linarith
  let ρ := ε/10^6
  have hr : 0 < ρ := by unfold ρ; positivity
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hv := inward_heavy hp hL
  letI := hv.1
  filter_upwards [origin_tail hv.2.2.1 (inward_interval_density hp hL) hA hr,
    rim_tail hp hL (show 0 < rimRate ρ by unfold rimRate; positivity) hA,
    end_slice_tail hp hL hr hA,eventually_ge_atTop 3,two_power_absorb hA' hA',
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 3),
    (ht.const_mul_atTop hr).eventually (eventually_ge_atTop 16)] with n h₁ h₂ h₃ hn hu hl hh
  intro σ hs
  rw [show ε = 10^6*ρ by unfold ρ; ring]
  apply (measureReal_mono (end_excess_subset hn hr hh hl hs)).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add ((measureReal_union_le _ _).trans (add_le_add h₁ (h₂ σ hs))) (h₃ σ hs)).trans
  linarith only [hu]

def endBoth (n : ℕ) (ε : ℝ) := {ξ : Path |
  ε*Real.log n < sideRoots ξ n 1 (endRegions n) + sideRoots ξ n (-1) (endRegions n)}

/-- The two endpoint regions in Appendix C.2.4, for both signs and either ordering. -/
theorem end_regions_tail {m b : Path} {L ε D : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hε : 0 < ε) (hd : 0 < D) :
    ∀ᶠ n : ℕ in atTop, (iidCoefficientMeasure (inwardLaw m b)).real
      (endBoth n ε ∪ (reverseCoefficientPrefix n ⁻¹' endBoth n ε)) ≤ (n:ℝ)^(-D) := by
  let ν := inwardLaw m b
  letI : IsProbabilityMeasure ν := (inward_heavy hp hL).1
  filter_upwards [end_side_tail hp hL (half_pos hε) (by positivity : 0 < D+1),
    eventually_ge_atTop 4] with n h hn
  have h₀ : endBoth n ε ⊆ endExcess n 1 (ε/2) ∪ endExcess n (-1) (ε/2) := by
    intro ξ
    simp only [endBoth,endExcess,mem_setOf_eq,mem_union]
    intro he
    by_contra! hi
    linarith
  have hb := (measureReal_mono (μ:=iidCoefficientMeasure ν) h₀).trans
    ((measureReal_union_le _ _).trans (add_le_add (h 1 (by norm_num)) (h (-1) (by norm_num))))
  apply (measureReal_union_le _ _).trans
  apply (add_le_add hb ((measureReal_preimage_le_of_preserving
    (measurePreserving_reverseCoefficientPrefix ν n) _).trans hb)).trans
  rw [show -(D+1) = -D-1 by ring,Real.rpow_sub_one (by positivity : (n:ℝ) ≠ 0)]
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  field_simp
  linarith only [hn']

end KacChapterSeven
