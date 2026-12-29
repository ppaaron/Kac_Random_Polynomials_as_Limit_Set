import KacLimitSet2611.RealRootMultiplicity
import KacLimitSet2611.KacSymmetricSignLimits
import KacLimitSet2611.RademacherEvenSeparability

/-! Sign polynomials have simple roots at every even degree. Sampling
those degrees gives the full distinct-root limit interval also for
multiplicity counts along the even subsequence. -/
open Filter MeasureTheory ProbabilityTheory Set

namespace KacLimitSet2611

theorem iidKac_symmetric_sign_even_separable
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hp : ν {1}=1/2) (hn : ν {-1}=1/2) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ n : ℕ, Even n → (kacPolynomial ξ n).Separable := by
  have hSign := (symmetric_sign_ae_signs_and_moments hp hn).1
  have hPath : ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ j : ℕ, ξ j=1 ∨ ξ j=(-1:ℝ) := by
    apply ae_all_iff.mpr
    intro j
    have hj : MeasurePreserving (fun ξ : ℕ → ℝ => ξ j) (iidCoefficientMeasure ν) ν :=
      ⟨measurable_pi_apply j,(iidCoefficient_hasLaw ν j).map_eq⟩
    exact hj.quasiMeasurePreserving.ae hSign
  filter_upwards [hPath] with ξ hξ n hEven
  exact kacPolynomial_separable_of_signs_of_even ξ n hEven hξ

theorem iidKac_symmetric_sign_even_multiplicity_limit_sets
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hp : ν {1}=1/2) (hn : ν {-1}=1/2) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      {a | MapClusterPt a atTop (fun n => normalizedRootCountWithMultiplicity ξ univ (2*n))} =
        Icc (1/Real.pi) (1/Real.pi+kacCriticalLevel) ∧
      {a | MapClusterPt a atTop (fun n => normalizedRootCountWithMultiplicity ξ {x | 1 < |x|} (2*n))} =
        Icc 0 kacCriticalLevel := by
  obtain ⟨_,hExp,hme,hsq⟩ := symmetric_sign_ae_signs_and_moments hp hn
  filter_upwards [iidKac_symmetric_sign_even_separable hp hn,
    iidKac_symmetric_sign_limit_intervals hp hn,
    iidKac_count_increments_of_finite_absolute_exponential_moment hExp hme hsq] with ξ hS hL hStep
  let φ (n : ℕ) := 2*n
  have hφ : StrictMono φ := fun i j h => Nat.mul_lt_mul_of_pos_left h (by decide)
  have hgap (n : ℕ) : φ (n+1)≤φ n+2 := by unfold φ; omega
  have hcase {A : Set ℝ} {l u : ℝ} (hI : HasKacLimitInterval (normalizedRootCount ξ A) l u)
      (hd : KacVanishingRootCountIncrement ξ A) :
      {a | MapClusterPt a atTop (fun n => normalizedRootCountWithMultiplicity ξ A (2*n))}=Icc l u := by
    have he : (fun n => normalizedRootCountWithMultiplicity ξ A (2*n)) =
        (normalizedRootCount ξ A ∘ φ) := by
      funext n
      have hnEven : Even (2*n) := ⟨n,by omega⟩
      have hSep : (kacPolynomial ξ (2*n)).Separable := hS (2*n) hnEven
      exact normalizedRootCountWithMultiplicity_eq_of_nodup (Polynomial.nodup_roots hSep) A
    rw [he]
    ext a
    change MapClusterPt a atTop (normalizedRootCount ξ A ∘ φ) ↔ a∈Icc l u
    rw [mapClusterPt_boundedGap_iff hφ hgap hd.2]
    constructor
    · exact fun ha => (hI.2.2.1 a).mp ha.tendsto_subseq
    · intro ha
      obtain ⟨ψ,hψ,ht⟩ := (hI.2.2.1 a).mpr ha
      exact ht.mapClusterPt.of_comp hψ.tendsto_atTop
  exact ⟨hcase hL.1 hStep.2,hcase hL.2 hStep.1⟩

end KacLimitSet2611
