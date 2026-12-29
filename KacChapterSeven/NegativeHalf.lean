import KacChapterSeven.CoreApproximation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem core_zone :
    CoupledZone 12 (coreInterval (basePower 12+11) 10) (1/(2*π)) := by
  intro ε he δ hd
  let B := basePower 12
  filter_upwards [core_good coreCut_growth (B+11) 10 hd he,core_approximation B,
    site_order (B+11) 10] with n hn h hsite
  obtain ⟨F,hF,hgood⟩ := hn
  refine ⟨alternatingKacCoefficients ⁻¹' F,
    (measureReal_preimage_le_of_preserving alternating_gaussian F).trans hF,?_⟩
  intro g hg x hx β hb
  obtain ⟨hr,hs,hj,hc⟩ := hgood (alternatingKacCoefficients g) hg
  have hu := jet_count_eq (horizon_pos n) hsite.2 hj (h g hr hs x hx β hb)
  unfold coreInterval
  rw [hu]
  exact hc

theorem negative_half_estimate : NegativeHalfEstimate :=
  negative_of_core (tapered_zone_of_gaussian (fun _ => isCompact_Icc) core_zone)

end KacChapterSeven
