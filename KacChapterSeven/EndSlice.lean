import KacChapterSeven.EndCard

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def annulusRoots (σ : ℝ) (n k : ℕ) (ξ : Path) : ℝ :=
  realRootCount (kacPolynomial (fun i => σ^i*ξ i) n) (annulusZone k)

def sliceExcess (rs : Finset ℕ) (n : ℕ) (σ ρ : ℝ) :=
  {ξ : Path | ρ*Real.log n ≤ ∑ k ∈ rs, annulusRoots σ n k ξ}

theorem slice_short {rs : Finset ℕ} {ρ δ : ℝ} {n : ℕ} (hr : 0 < ρ) (hn : 3 ≤ n)
    (hs : ∀ k ∈ rs, inAnnulusRange n k ρ)
    (hc : (rs.card:ℝ)*Real.log (Real.log n) ≤ δ*Real.log n) (σ : ℝ) :
    sliceExcess rs n σ ρ ⊆ shortAnnuli n (fun _ => σ) δ ρ := by
  intro ξ hx
  let f := fun k : ℕ => (false,k)
  have hi : Function.Injective f := fun i j h => congrArg Prod.snd h
  refine ⟨rs.image f,?_,?_,?_⟩
  · intro s h
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
    exact (mem_annulusFamily hr hn (f k)).mpr (hs k hk)
  · rwa [Finset.card_image_of_injective _ hi]
  · rw [Finset.sum_image hi.injOn]
    exact hx

theorem end_small {δ ρ : ℝ} (hd : 0 < δ) (hr : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, ∀ σ : ℝ,
      sliceExcess (endIndices n ρ) n σ ρ ⊆ shortAnnuli n (fun _ => σ) δ ρ := by
  classical
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3, (Real.tendsto_log_atTop.comp ht).eventually
    (eventually_ge_atTop 1),ht.eventually (sqrt_log_gap (by positivity : 0 < δ/52))]
    with n hn hl hh
  intro σ
  apply slice_short hr hn (fun k hk => (Finset.mem_filter.mp hk).2.1)
  change 1 ≤ Real.log (Real.log n) at hl
  have hs : √(Real.log n) ≤ Real.log n := by
    have := (row_depth hn).1
    exact Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  have hv := mul_le_mul_of_nonneg_left hs hd.le
  linarith only [hv,hh,mul_le_mul_of_nonneg_right (end_card hr hn hl)
    (zero_le_one.trans hl)]

theorem end_slice_tail {m b : Path} {L ρ D : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hr : 0 < ρ) (hd : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ σ : ℝ, |σ| = 1 →
      (iidCoefficientMeasure (inwardLaw m b)).real (sliceExcess (endIndices n ρ) n σ ρ)
        ≤ (n:ℝ)^(-D) := by
  letI := (inward_heavy hp hL).1
  obtain ⟨δ,hδ,h⟩ := short_annuli_tail hp hL hr hd
  filter_upwards [h,end_small hδ hr] with n hn he
  intro σ hσ
  exact (measureReal_mono (he σ)).trans (hn _ (fun _ => hσ))

end KacChapterSeven
