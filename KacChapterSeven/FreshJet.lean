import KacChapterSeven.SamplingChoice
import KacFiniteMomentLimitSet.MaskedFilteredJetRate

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def layerJetEvent (m b : Path) (α : Path) (η γ t h : ℝ) (E D : Finset ℕ)
    (z : Fin ⌊η*h⌋₊ → ℝ) :=
  {w : MarkTable | ∀ j, |filteredNormalizedLogJet (finiteExponentFilter E) t ⌈1/8*h⌉₊
    (kacOriginJetSupport t (1/32) (1/4) h) D
    (fun i => α i*(localCoeff m b i (w i)/scaleSD m b t⁻¹)) j - z j| ≤ Real.exp (-γ*h)}

theorem expansive_phase_noise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (α : Path) (hα : ∀ i, 1 ≤ |α i|) {r p : ℝ}
    (hν : ∀ i z, (P.map (X i)).real (Icc (z-r) (z+r)) ≤ 1-p) (i : ℕ) (z : ℝ) :
    (P.map (phaseCoefficientArray X α i)).real (Icc (z-r) (z+r)) ≤ 1-p := by
  apply le_trans _ (hν i (z/α i))
  rw [map_measureReal_apply (phaseCoefficientArray_measurable X hX α i) measurableSet_Icc,
    map_measureReal_apply (hX i) measurableSet_Icc]
  refine measureReal_mono ?_
  intro w hw
  change z-r ≤ α i*X i w ∧ α i*X i w ≤ z+r at hw
  have ha := abs_pos.mp (zero_lt_one.trans_le (hα i))
  have hh : |X i w - z/α i| ≤ r := by
    apply (le_mul_of_one_le_left (abs_nonneg _) (hα i)).trans
    rw [←abs_mul,mul_sub,mul_div_cancel₀ _ ha,abs_le]
    constructor <;> linarith only [hw.1,hw.2]
  change z/α i-r ≤ X i w ∧ X i w ≤ z/α i+r
  rw [abs_le] at hh
  constructor <;> linarith only [hh.1,hh.2]

set_option maxHeartbeats 800000 in
theorem expansive_jet_rate {m b : Path} {L η γ ε A : ℝ}
    (hp : InwardParameters L m b) (hL : 30 ≤ L)
    (hη : 0 < η) (hγ : 0 < γ) (hA : 0 < A)
    (hε : ε ≤ η/16) (hGap : 8*η ≤ (1/4:ℝ)-1/8)
    (hBase : 1 ≤ 16*Real.exp 1*(1/4:ℝ)/η)
    (hExponent : η*Real.log (16*Real.exp 1*(1/4:ℝ)/η)+9*η^2/(1/8:ℝ)+
      (Real.log (1+4*(1/4:ℝ))+1)*ε ≤ γ/2) :
    ∃ δ > 0, ∃ H ≥ 1, ∀ T t h : ℝ, 3 ≤ T → 1/T^6+2/Real.log T ≤ δ →
      0 < t → t ≤ 1/8 → Real.log T ≤ t⁻¹ → H ≤ h → 2*jetFloor L γ T ≤ h →
      ∀ (α : Path), (∀ i, 1 ≤ |α i|) → ∀ E D : Finset ℕ,
      (E.card:ℝ)*Real.log (Real.exp 1+h) ≤ ε*h →
      kacOriginJetSupport t (1/32) (1/4) h ⊆ D →
      (∀ i ∈ D, t⁻¹/T^6 ≤ (i:ℝ)+1) →
      ∀ z : Fin ⌊η*h⌋₊ → ℝ, (tableLaw m).real (layerJetEvent m b α η γ t h E D z) ≤
        Real.exp (-(A*h)) := by
  have hm := all_scales hp (by linarith)
  letI := table_probability hm
  obtain ⟨δ,hδ,H,hH,hnum⟩ := variable_jet_rate (1/4) hη hγ hA
  refine ⟨δ,hδ,max H (8/η),hH.trans (le_max_left _ _),?_⟩
  intro T t h hT hδ' ht ht' hx hh hh' α hα E D hE hD hD' z
  obtain ⟨X,r,p,hi,hX,hr,hp',hp₁,htp,hgain,hν,hlocal⟩ := sampling_choice hp hL hT ht hx hγ hh'
  let Y := phaseCoefficientArray X α
  have hY := phaseCoefficientArray_independent X hi α
  have hYm := phaseCoefficientArray_measurable X hX α
  have hYν := expansive_phase_noise X hX α hα hν
  have hh₀ := (le_max_left _ _).trans hh
  have hLarge : 8 ≤ η*h := by
    rw [mul_comm]
    exact (div_le_iff₀ hη).mp ((le_max_right _ _).trans hh)
  have hholes : 2*(∅ : Finset ℕ).card+8 ≤ ⌊t⁻¹⌋₊ := by
    simp only [Finset.card_empty,mul_zero,zero_add]
    apply Nat.le_floor
    rw [inv_eq_one_div,le_div_iff₀ ht]
    push_cast
    linarith
  have hinc : kacOriginJetSupport t (1/32) (1/4) h \ ∅ ⊆ D := by simpa using hD
  have hprob := admissible_filtered_logJet_small_box hY hYm hr hp' hp₁ hYν ht ht'
    (hH.trans hh₀) (by norm_num : (0:ℝ) < 1/8) (by norm_num : (1:ℝ)/32 ≤ 1/8)
    (by norm_num : (1:ℝ)/8 < 1/4) hη hLarge hε hGap hBase hExponent E ∅ D hE
    hholes hinc z
  apply le_trans _ (hprob.trans (hnum t h _ _ ht hr hp' (htp.trans hδ') hh₀
    hgain))
  refine measureReal_mono ?_
  intro w hw j
  have he (i : ℕ) (hi : i ∈ D) : Y i w =
      α i*(localCoeff m b i (w i)/scaleSD m b t⁻¹) := by
    exact congrArg (α i * ·) (hlocal i (hD' i hi) w)
  specialize hw j
  unfold filteredNormalizedLogJet linearCoefficientJet at hw ⊢
  convert hw using 4
  rename_i i hi
  exact congrArg (_ * ·) (he i hi)

theorem fresh_jet_rate {m b : Path} {L η γ ε A : ℝ}
    (hp : InwardParameters L m b) (hL : 30 ≤ L)
    (hη : 0 < η) (hγ : 0 < γ) (hA : 0 < A)
    (hε : ε ≤ η/16) (hGap : 8*η ≤ (1/4:ℝ)-1/8)
    (hBase : 1 ≤ 16*Real.exp 1*(1/4:ℝ)/η)
    (hExponent : η*Real.log (16*Real.exp 1*(1/4:ℝ)/η)+9*η^2/(1/8:ℝ)+
      (Real.log (1+4*(1/4:ℝ))+1)*ε ≤ γ/2) :
    ∃ δ > 0, ∃ H ≥ 1, ∀ T t h : ℝ, 3 ≤ T → 1/T^6+2/Real.log T ≤ δ →
      0 < t → t ≤ 1/8 → Real.log T ≤ t⁻¹ → H ≤ h → 2*jetFloor L γ T ≤ h →
      ∀ (α : Path), (∀ i, |α i| = 1) → ∀ E D : Finset ℕ,
      (E.card:ℝ)*Real.log (Real.exp 1+h) ≤ ε*h →
      kacOriginJetSupport t (1/32) (1/4) h ⊆ D →
      (∀ i ∈ D, t⁻¹/T^6 ≤ (i:ℝ)+1) →
      ∀ z : Fin ⌊η*h⌋₊ → ℝ, (tableLaw m).real (layerJetEvent m b α η γ t h E D z) ≤
        Real.exp (-(A*h)) := by
  obtain ⟨δ,hδ,H,hH,hf⟩ := expansive_jet_rate hp hL hη hγ hA hε hGap hBase hExponent
  exact ⟨δ,hδ,H,hH,fun T t h hT hδ' ht ht' hx hh hh' α hα =>
    hf T t h hT hδ' ht ht' hx hh hh' α (fun i => (hα i).ge)⟩

end KacChapterSeven
