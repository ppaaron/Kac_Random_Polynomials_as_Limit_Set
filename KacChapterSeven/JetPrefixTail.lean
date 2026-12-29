import KacChapterSeven.JetSelection

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

set_option maxHeartbeats 800000 in
theorem layer_joint_rate {m b : Path} {L η γ ε A : ℝ}
    (hp : InwardParameters L m b) (hL : 30 ≤ L)
    (hη : 0 < η) (hγ : 0 < γ) (hA : 0 < A)
    (hε : ε ≤ η/16) (hGap : 8*η ≤ (1/4:ℝ)-1/8)
    (hBase : 1 ≤ 16*Real.exp 1*(1/4:ℝ)/η)
    (hExponent : η*Real.log (16*Real.exp 1*(1/4:ℝ)/η)+9*η^2/(1/8:ℝ)+
      (Real.log (1+4*(1/4:ℝ))+1)*ε ≤ γ/2) :
    ∃ δ > 0, ∃ H ≥ 1, ∀ T : ℝ, 3 ≤ T → 1/T^6+2/Real.log T ≤ δ →
      ∀ (S : Finset RowIndex) (h t : RowIndex → ℝ) (α : Bool → Path) (E : RowIndex → Finset ℕ),
      (∀ r, 0 < h r) → (∀ σ i, |α σ i| = 1) →
      (∀ r ∈ S, 0 < t r ∧ t r ≤ 1/8 ∧ Real.log T ≤ (t r)⁻¹) →
      (∀ r ∈ S, 1 ≤ t r*2^r.2 ∧ t r*2^r.2 ≤ 2) →
      (∀ r ∈ S, H ≤ h r ∧ 2*jetFloor L γ T ≤ h r) →
      (∀ r ∈ S, ((E r).card:ℝ)*Real.log (Real.exp 1+h r) ≤ ε*h r) →
      ∀ z : ∀ r, Fin ⌊η*h r⌋₊ → ℝ,
      (tableLaw m).real (⋂ r ∈ S, layerJetEvent m b (α r.1) η γ (t r) (h r) (E r)
        (jetPrefix r.2 (h r)) (z r)) ≤ Real.exp (-(A * ∑ r ∈ S, h r)) := by
  obtain ⟨δ,hδ,H,hH,hf⟩ := fresh_jet_rate hp hL hη hγ (by positivity : 0 < 46*A)
    hε hGap hBase hExponent
  refine ⟨δ,hδ,H,hH,?_⟩
  intro T hT hδ' S h t α E hh hα ht hd hl he z
  refine selected_layer_jets (all_scales hp (by linarith)) b S h t hh α E hA ?_ z
  intro r hr
  obtain ⟨hr₀,hr₁,hr₂⟩ := ht r hr
  obtain ⟨hd₁,hd₂⟩ := hd r hr
  exact hf T (t r) (h r) hT hδ' hr₀ hr₁ hr₂ (hl r hr).1 (hl r hr).2
    (α r.1) (hα _) (E r) (jetWindow r.2 (h r)) (he r hr)
    (KacFiniteMomentLimitSet.kacOriginJetSupport_subset_fixed_dyadic_window hr₀ (hh r).le _ hd₁ hd₂)
    (fun _ hi => jetWindow_lower hT hr₀ (hH.trans (hl r hr).1) hd₁ hi)

end KacChapterSeven
