import KacChapterSeven.StripProbability

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem last_zone (D : ℕ) : TaperedZone (lastInterval D) 0 := by
  let r := 2*D+2
  let P := r*3+1
  apply tapered_zone_of_gaussian (P := P) (fun _ => isCompact_Icc)
  intro ε he δ hd
  filter_upwards [strip_tends (by unfold r; omega : 2 ≤ r) (half_pos hd) he,
    strip_approx_bound r P (by unfold P; omega), alternating_tends (half_pos hd),
    horizon_growth.eventually (eventually_ge_atTop 2),eventually_gt_atTop 0]
    with n h herr hl ht hn
  let A := logHorizon n^r
  obtain ⟨ha,hex,hna,hp,hj⟩ := h
  refine ⟨alternatingLoss (logHorizon n) n ∪ stripLoss A n,
    (measureReal_union_le _ _).trans (by linarith only [hp,hl]),?_⟩
  intro g hg x hx β hb
  have ht' := horizon_pos n
  have hu := strip_transfer hn (by linarith only [ht]) (by positivity) ha hex hna herr hx hb
    (fun h₁ => hg (Or.inl h₁)) (fun h₁ => hg (Or.inr h₁))
  have hw : lastInterval D n ⊆ Icc (1-A/n) 1 := Icc_subset_Icc_left (strip_width D hn ht)
  have hv := Nat.cast_le (α:=ℝ) |>.mpr ((realRootCount_mono _ hw).trans hu)
  push_cast at hv
  rw [zero_add]
  exact hv.trans hj

theorem negative_of_core {R D : ℕ}
    (hc : TaperedZone (coreInterval R D) (1/(2*π))) : NegativeHalfEstimate :=
  negative_of_zones hc (last_zone D)

end KacChapterSeven
