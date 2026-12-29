import KacChapterSeven.EndpointLimits
import KacChapterSeven.SplitCoefficients

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def translatedCount (σ t : ℝ) (n : ℕ) (ξ : Path) :=
  shallowLogRootCount (translateRow t (fun i => σ^i*ξ i)) n t

theorem translated_meas (σ t : ℝ) (n : ℕ) : Measurable (translatedCount σ t n) :=
  (measurable_shallowLogRootCount n t).comp (measurable_pi_lambda _ fun i =>
    measurable_const.mul (measurable_const.mul (measurable_pi_apply i)))

theorem endpoint_conditional {m b : Path} {L ρ A B : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hr : 0 < ρ) (hA : 0 < A) (hb : 0 < B) :
    ∀ᶠ n : ℕ in atTop, ∀ (σ : ℝ), |σ| = 1 → ∀ a c, RowOffsets m b a c B n →
      (tableLaw m).real {w | 2*endpointHeight ρ n ≤
        translatedCount σ (endpointTime ρ n) n (restoredCoeff m b a w)} ≤
          (n:ℝ)^(-A)+(n:ℝ)^(-A) := by
  letI := table_probability (all_scales hp (by linarith))
  obtain ⟨δ,hδ,H,_,hg⟩ := endpoint_jet_rate hp hL (div_pos hA hr)
  let T := fun n : ℕ => Real.log n
  have ht : Tendsto T atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hv₁ : Tendsto (fun n => 1/(T n)^6) atTop (𝓝 0) := by
    simp only [one_div]
    exact ((tendsto_pow_atTop (by norm_num : (6:ℕ) ≠ 0)).comp ht).inv_tendsto_atTop
  have hv : Tendsto (fun n => 1/(T n)^6+2/Real.log (T n)) atTop (𝓝 0) := by
    simpa using hv₁.add (tendsto_const_nhds (x:=(2:ℝ)) |>.div_atTop (Real.tendsto_log_atTop.comp ht))
  filter_upwards [endpoint_limits hr hL hb A,ht.eventually (eventually_ge_atTop 3),
    (endpoint_height_limit hr).eventually (eventually_ge_atTop H),hv.eventually (ge_mem_nhds hδ)]
    with n hn ht₀ hh hδ'
  intro σ hσ a c ho
  obtain ⟨he,hx,hl⟩ := hn
  let t := endpointTime ρ n
  let h := endpointHeight ρ n
  have htail := hg n h t (T n) A B he ht₀ hδ' hx hh hl σ hσ _ (he.afford ho)
    (offsetJet m b (translateRow t a) σ t n h (endpointFilter n c h))
  have hn' := he.degree
  have ha : Real.exp (-(A/ρ*h)) ≤ (n:ℝ)^(-A) := by
    rw [Real.rpow_def_of_pos (by positivity),Real.exp_le_exp]
    have hu : ρ*Real.log n ≤ h := Nat.le_ceil _
    have hv' := mul_le_mul_of_nonneg_left hu (div_pos hA hr).le
    rw [←mul_assoc,div_mul_cancel₀ _ hr.ne'] at hv'
    linarith
  apply le_trans _ ((measureReal_union_le _ _).trans
    (add_le_add (local_tail hp hL hA.le he.degree) (htail.trans ha)))
  refine measureReal_mono ?_
  intro w hw
  by_cases hs : w ∈ localFailure L A n m b
  · exact Or.inl hs
  have hrw : LayerRow m b L A σ w n h :=
    ⟨hp,hL,hA.le,he.degree,hs,hσ,by linarith only [he.floor],
      by linarith only [he.depth,he.floor],he.price⟩
  right
  apply hrw.translated_witness he ho
  change 2*h ≤ translatedCount σ t n (restoredCoeff m b a w) at hw
  rw [translatedCount,restored_signed] at hw
  exact hw

end KacChapterSeven
