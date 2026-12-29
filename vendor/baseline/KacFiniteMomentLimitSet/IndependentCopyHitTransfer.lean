import KacFiniteMomentLimitSet.IndependentBlockCopies
import KacFiniteMomentLimitSet.ParityHitDivergence

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set KacLimitSet2611
open scoped ENNReal

namespace KacFiniteMomentLimitSet

theorem iIndepSet_preimages_of_iIndepFun
    {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : ℕ → Ω → Γ) (hG : ∀ b, Measurable (G b)) (hInd : iIndepFun G P)
    (E : ℕ → Set Γ) (hE : ∀ b, MeasurableSet (E b)) :
    iIndepSet (fun b => G b ⁻¹' E b) P := by
  apply (iIndepSet_iff_meas_biInter (fun b => (hE b).preimage (hG b))).mpr
  intro S
  exact hInd.measure_inter_preimage_eq_mul S (fun b _ => hE b)

theorem independent_copies_frequent_hit_transfer
    {Ω Γ Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace Λ]
    {R : Measure Ω} [IsProbabilityMeasure R]
    {ν : Measure Γ} [IsProbabilityMeasure ν] {μ : Measure Λ} [IsProbabilityMeasure μ]
    (G : ℕ → Ω → Γ) (hG : ∀ b, MeasurePreserving (G b) R ν)
    (Y : ℕ → (ℕ → Ω) → Λ)
    (hY : ∀ r < 2, MeasurePreserving (Y r) (Measure.infinitePi (fun _ : ℕ => R)) μ)
    (E : ℕ → Set Γ) (hE : ∀ b, MeasurableSet (E b))
    (hFreq : ∀ᵐ g ∂ν, ∃ᶠ b : ℕ in atTop, g ∈ E b)
    (Target : ℕ → Set Λ) (hTarget : ∀ b, MeasurableSet (Target b))
    (hTransfer : ∀ r < 2, ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => R), ∀ᶠ j : ℕ in atTop,
      G (parityDyadicBlock r j) (ω (parityDyadicBlock r j)) ∈ E (parityDyadicBlock r j) →
        Y r ω ∈ Target (parityDyadicBlock r j)) :
    ∀ᵐ ξ ∂μ, ∃ᶠ b : ℕ in atTop, ξ ∈ Target b := by
  obtain ⟨r, hr, hDiv⟩ := exists_parity_divergent_of_ae_frequent E hFreq
  let P := Measure.infinitePi (fun _ : ℕ => R)
  let H (j : ℕ) (ω : ℕ → Ω) := G (parityDyadicBlock r j) (ω (parityDyadicBlock r j))
  have hH (j : ℕ) : MeasurePreserving (H j) P ν := copy_map_preserving G hG _
  have hInd : iIndepFun H P :=
    (independent_copy_maps R G (fun b => (hG b).measurable)).precomp (parityDyadicBlock_strictMono r).injective
  let B (j : ℕ) : Set (ℕ → Ω) := H j ⁻¹' E (parityDyadicBlock r j)
  have hB (j : ℕ) : MeasurableSet (B j) := (hE _).preimage (hH j).measurable
  have hBInd : iIndepSet B P := iIndepSet_preimages_of_iIndepFun H (fun j => (hH j).measurable)
    hInd (fun j => E (parityDyadicBlock r j)) (fun j => hE _)
  have hBProb (j : ℕ) : P (B j) = ν (E (parityDyadicBlock r j)) :=
    (hH j).measure_preimage (hE _).nullMeasurableSet
  have hBDiv : ∑' j : ℕ, P (B j) = ⊤ := by simpa only [hBProb] using hDiv
  have hHit := ae_frequently_mem_of_independent_divergence hB hBInd hBDiv
  have hPath : ∀ᵐ ω ∂P, ∃ᶠ b : ℕ in atTop, Y r ω ∈ Target b := by
    filter_upwards [hHit, hTransfer r hr] with ω hHit hTransfer
    have hSuccess : ∃ᶠ j : ℕ in atTop, Y r ω ∈ Target (parityDyadicBlock r j) :=
      (hHit.and_eventually hTransfer).mono (fun j hj => hj.2 hj.1)
    apply frequently_atTop.mpr
    intro N
    obtain ⟨j, hj, hN⟩ := (hSuccess.and_eventually
      ((parityDyadicBlock_tendsto r).eventually (eventually_ge_atTop N))).exists
    exact ⟨parityDyadicBlock r j, hN, hj⟩
  have hSet : MeasurableSet {ξ : Λ | ∃ᶠ b : ℕ in atTop, ξ ∈ Target b} := by
    have hEq : {ξ : Λ | ∃ᶠ b : ℕ in atTop, ξ ∈ Target b} = limsup Target atTop := by
      ext ξ
      exact mem_limsup_iff_frequently_mem.symm
    rw [hEq]
    exact MeasurableSet.measurableSet_limsup hTarget
  have hPush := (ae_map_iff (hY r hr).measurable.aemeasurable hSet).mpr hPath
  rwa [(hY r hr).map_eq] at hPush

end KacFiniteMomentLimitSet
