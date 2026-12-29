import KacChapterSeven.TranslatedWitness

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem layer_jet_enlarge {m b α : Path} (hm : ∀ i, 2 ≤ m i) {η γ t h C : ℝ}
    {E D V : Finset ℕ} (hd : D ⊆ V) (hc : 0 ≤ C)
    (ho : ∀ z : Fin ⌊η*h⌋₊ → ℝ,
      (tableLaw m).real (layerJetEvent m b α η γ t h E D z) ≤ C)
    (z : Fin ⌊η*h⌋₊ → ℝ) :
    (tableLaw m).real (layerJetEvent m b α η γ t h E V z) ≤ C := by
  letI := table_probability hm
  simp_rw [layerJet_linear] at ho ⊢
  have ha := measureReal_linearJet_inter_le_of_disjoint_section
    (localVariable_independent hm b) (localVariable_meas m b) (V \ D) D Finset.sdiff_disjoint
    (layerJetWeight m b α η t h E) (Real.exp (-γ*h)) C hc Set.univ MeasurableSet.univ ho z
  simpa only [Set.mem_univ,true_and,Finset.sdiff_union_of_subset hd,Set.setOf_true,
    probReal_univ,mul_one] using ha

theorem endpoint_jet_rate {m b : Path} {L R : ℝ}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hr : 0 < R) :
    ∃ δ > 0, ∃ H ≥ 1, ∀ (n h : ℕ) (t T A B : ℝ),
      EndpointParameters L A B t n h → 3 ≤ T → 1/T^6+2/Real.log T ≤ δ →
      Real.log T ≤ t⁻¹ → H ≤ (h:ℝ) → 2*jetFloor L (1/256) T ≤ h →
      ∀ (σ : ℝ), |σ| = 1 → ∀ (E : Finset ℕ), filterAffordable E h →
      ∀ z : Fin ⌊jetFraction*h⌋₊ → ℝ,
        (tableLaw m).real (layerJetEvent m b (translationPhase t σ) jetFraction (1/256)
          t h E (Finset.range (n+1)) z) ≤ Real.exp (-(R*h)) := by
  obtain ⟨δ,hδ,H,hH,hg⟩ := expansive_jet_rate hp hL
    (by norm_num [jetFraction] : 0 < jetFraction) (by norm_num : (0:ℝ)<1/256) hr
    (by norm_num [removalFraction,jetFraction] : removalFraction ≤ jetFraction/16)
    (by norm_num [jetFraction]) layer_jet_base layer_jet_exponent
  refine ⟨δ,hδ,H,hH,?_⟩
  intro n h t T A B he hT hd ht hh hl σ hσ E hE z
  have hs : jetSupport t h ⊆ Finset.range (n+1) := by
    intro i hi
    have hu := ((mem_kacOriginJetSupport he.pos i).mp hi).2
    have hi' : (i:ℝ) < n := lt_of_mul_lt_mul_left
      (by linarith only [he.edge,hu] : t*i < t*n) he.pos.le
    exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (by exact_mod_cast hi'))
  refine layer_jet_enlarge (all_scales hp (by linarith)) hs (by positivity) ?_ z
  apply hg T t h hT hd he.pos he.small ht hh hl _ _ E _ hE (Finset.Subset.refl _)
  · intro i hi
    have hl' := ((mem_kacOriginJetSupport he.pos i).mp hi).1
    have ht' := one_le_pow₀ (show 1 ≤ T by linarith) (n:=6)
    apply (div_le_self (inv_nonneg.mpr he.pos.le) ht').trans
    rw [inv_eq_one_div,div_le_iff₀ he.pos]
    linarith only [he.pos,he.floor,hl']
  · intro i
    rw [translationPhase,abs_mul,abs_pow,hσ,one_pow,mul_one,abs_of_pos (Real.exp_pos _)]
    exact Real.one_le_exp (mul_nonneg he.pos.le (by positivity))

end KacChapterSeven
