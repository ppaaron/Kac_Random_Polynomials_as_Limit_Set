import KacLimitSet2611.KacLimitIntervalTheorem

/-! Algebraic multiplicity for the real roots of a finite Kac polynomial,
and the limit-set transfer on a path with eventual simple roots. -/
open Filter MeasureTheory Set
open scoped Topology

namespace KacLimitSet2611

noncomputable def realRootCountWithMultiplicity (p : Polynomial ℝ) (A : Set ℝ) : ℕ := by
  classical
  exact (p.roots.filter (fun x => x∈A)).card

theorem realRootCountWithMultiplicity_eq_of_nodup {p : Polynomial ℝ} (h : p.roots.Nodup)
    (A : Set ℝ) : realRootCountWithMultiplicity p A=realRootCount p A := by
  classical
  have hF := h.filter (fun x => x∈A)
  have he : (p.roots.filter (fun x => x∈A)).toFinset = p.roots.toFinset.filter (fun x => x∈A) := by
    ext x
    simp only [Multiset.mem_toFinset,Multiset.mem_filter,Finset.mem_filter]
  unfold realRootCountWithMultiplicity realRootCount
  rw [←he,←Multiset.toFinset_eq hF]
  rfl

noncomputable def normalizedRootCountWithMultiplicity (ξ : ℕ → ℝ) (A : Set ℝ) (n : ℕ) : ℝ :=
  (realRootCountWithMultiplicity (kacPolynomial ξ n) A:ℝ)/Real.log (n:ℝ)

theorem normalizedRootCountWithMultiplicity_eq_of_nodup {ξ : ℕ → ℝ} {n : ℕ}
    (h : (kacPolynomial ξ n).roots.Nodup) (A : Set ℝ) :
    normalizedRootCountWithMultiplicity ξ A n=normalizedRootCount ξ A n := by
  simp only [normalizedRootCountWithMultiplicity,normalizedRootCount,realRootCountWithMultiplicity_eq_of_nodup h]

theorem hasKacLimitInterval_congr {f g : ℕ → ℝ} {l u : ℝ}
    (hEq : f=ᶠ[atTop]g) (h : HasKacLimitInterval g l u) : HasKacLimitInterval f l u := by
  have hcluster (a : ℝ) : MapClusterPt a atTop f ↔ MapClusterPt a atTop g := by
    unfold MapClusterPt
    rw [Filter.map_congr hEq]
  refine ⟨?_,?_,fun a => ?_,?_⟩
  · rw [Filter.liminf_congr hEq]
    exact h.1
  · rw [Filter.limsup_congr hEq]
    exact h.2.1
  · have hsub (φ : ℕ → ℕ) (hφ : StrictMono φ) : (f ∘ φ)=ᶠ[atTop](g ∘ φ) :=
      hEq.comp_tendsto hφ.tendsto_atTop
    rw [← (h.2.2.1 a)]
    constructor
    · rintro ⟨φ,hφ,ht⟩
      exact ⟨φ,hφ,ht.congr' (hsub φ hφ)⟩
    · rintro ⟨φ,hφ,ht⟩
      exact ⟨φ,hφ,ht.congr' (hsub φ hφ).symm⟩
  · rw [←h.2.2.2]
    ext a
    simp only [mem_iInter]
    constructor
    · intro hf M hM
      have hv : MapClusterPt a atTop f := by
        apply mapClusterPt_atTop_iff_forall_mem_closure.mpr
        intro N
        exact closure_mono (image_mono (Ici_subset_Ici.mpr (le_max_left N 2)))
          (hf (max N 2) (le_max_right N 2))
      exact (mapClusterPt_atTop_iff_forall_mem_closure.mp ((hcluster a).mp hv)) M
    · intro hg M hM
      have hv : MapClusterPt a atTop g := by
        apply mapClusterPt_atTop_iff_forall_mem_closure.mpr
        intro N
        exact closure_mono (image_mono (Ici_subset_Ici.mpr (le_max_left N 2)))
          (hg (max N 2) (le_max_right N 2))
      exact (mapClusterPt_atTop_iff_forall_mem_closure.mp ((hcluster a).mpr hv)) M

theorem iidKac_multiplicity_limit_intervals_of_eventually_simple
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hExp : HasAbsoluteExponentialMoment ν) (hme : (∫ x : ℝ,x ∂ν)=0)
    (hsq : (∫ x : ℝ,x^2 ∂ν)=1)
    (hSimple : ∀ᵐ ξ ∂iidCoefficientMeasure ν, ∀ᶠ n : ℕ in atTop, (kacPolynomial ξ n).roots.Nodup) :
    ∀ᵐ ξ ∂iidCoefficientMeasure ν,
      HasKacLimitInterval (normalizedRootCountWithMultiplicity ξ univ) (1/Real.pi)
        (1/Real.pi+kacCriticalLevel) ∧
      HasKacLimitInterval (normalizedRootCountWithMultiplicity ξ {x | 1 < |x|}) 0 kacCriticalLevel := by
  filter_upwards [iidKac_theorem_one_two hExp hme hsq,hSimple] with ξ h hS
  have he (A : Set ℝ) : (normalizedRootCountWithMultiplicity ξ A)=ᶠ[atTop](normalizedRootCount ξ A) :=
    hS.mono (fun _ hn => normalizedRootCountWithMultiplicity_eq_of_nodup hn A)
  exact ⟨hasKacLimitInterval_congr (he _) h.1,hasKacLimitInterval_congr (he _) h.2⟩

end KacLimitSet2611
