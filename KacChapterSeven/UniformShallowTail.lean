import KacChapterSeven.StageCompact
import KacChapterSeven.StageAnnulus
import KacChapterSeven.RemainingRegions
import KacSecondMomentLimitSet.InitialTanhAE

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet KacSecondMomentLimitSet

theorem stage_shallow_tail {V δ : ℝ} (hv : 0 < V) (hd : 0 < δ) :
    ∃ K > 0, ∀ᶠ b in atTop, ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      StageAtMost V ν → ∀ n ∈ Finset.Ico (2^b) (2*2^b),
        (iidCoefficientMeasure ν).real {x | δ * dyadicLogScale b <
          forwardSignedRootCount x n (Icc 0 (Real.tanh (centralStart b)))} ≤
          K * Real.exp (-(2 * dyadicLogScale b)) := by
  obtain ⟨u,K,hK,hA⟩ := stage_initial_annulus_count_tail hv kacBinaryPhase kacBinaryPhase_abs
    (half_pos hd) (by norm_num : (0:ℝ) < 2)
  obtain ⟨hc,hr,hR⟩ := initial_compact_radius_geometry u
  obtain ⟨J,hJ,hC⟩ := stage_initial_compact_count_tail hv kacBinaryPhase kacBinaryPhase_abs
    hc hr hR (half_pos hd) (by norm_num : (0:ℝ) < 2)
  refine ⟨J+K,add_pos hJ hK,?_⟩
  filter_upwards [dyadicLogScale_tendsto.eventually hA,dyadicLogScale_tendsto.eventually hC,
    dyadicLogScale_tendsto.eventually eventually_tanh_middle_start_geometry] with b ha hb ht
  intro ν _ hν n hn
  have hn' : Real.exp (dyadicLogScale b) ≤ (n:ℝ) := by
    rw [dyadicLogScale_exp]
    exact Nat.cast_le.mpr (Finset.mem_Ico.mp hn).1
  let T := dyadicLogScale b
  let C (x : Path) := ∑ σ : Bool, (realRootCount
    (kacPolynomial (fun i => kacBinaryPhase σ i * x i) n)
    (Icc 0 (Real.exp (-(1 / (2:ℝ)^u)))) : ℝ)
  let A (x : Path) := ∑ s ∈ initialWindowRows u T,
    (dyadicShallowAnnulusCount kacBinaryPhase x n s : ℝ)
  have hsub : {x | δ*T < forwardSignedRootCount x n (Icc 0 (Real.tanh (centralStart b)))} ⊆
      {x | δ/2*T ≤ C x} ∪ {x | δ/2*T ≤ A x} := by
    intro x hx
    have he : forwardSignedRootCount x n (Icc 0 (Real.tanh (centralStart b))) ≤ C x + A x := by
      rw [← forwardSignedRootCount_binary_sum]
      unfold C A centralStart T
      exact_mod_cast initial_tanh_root_count_le_compact_annuli kacBinaryPhase x n u ht.1
    simp only [mem_union,mem_setOf_eq] at *
    by_contra! HH
    linarith only [HH.1,HH.2,hx,he]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add (hb ν hν n hn') (ha ν hν n hn')).trans_eq (add_mul _ _ _).symm))

theorem stage_shallow_dyadic {V δ : ℝ} (hv : 0 < V) (hd : 0 < δ) :
    ∃ K > 0, ∀ᶠ b in atTop, ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      StageAtMost V ν → (iidCoefficientMeasure ν).real (shallowBad δ b) ≤ K * budget b := by
  obtain ⟨K,hK,h⟩ := stage_shallow_tail hv hd
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [h] with b hb
  intro ν _ hν
  let I := Finset.Ico (2^b) (2*2^b)
  let E (n : ℕ) := {x | δ*dyadicLogScale b <
    forwardSignedRootCount x n (Icc 0 (Real.tanh (centralStart b)))}
  let F (j : I × Bool) := endpointCoefficientRow j.2 j.1 ⁻¹' E j.1
  have hsub : shallowBad δ b ⊆ ⋃ j, F j := by
    rintro x ⟨n,hn,r,hx⟩
    exact mem_iUnion.mpr ⟨(⟨n,hn⟩,r),hx⟩
  have he (j : I × Bool) : (iidCoefficientMeasure ν).real (F j) ≤
      K * Real.exp (-(2 * dyadicLogScale b)) :=
    (measureReal_preimage_le_of_preserving (endpointCoefficientRow_preserving j.2 j.1.val)
      (E j.1.val)).trans (hb ν hν _ j.1.property)
  apply (measureReal_mono hsub).trans
  apply (measureReal_iUnion_fintype_le F).trans
  apply (Finset.sum_le_sum (s := Finset.univ) fun j _ => he j).trans
  have hcount : I.card = 2^b := by unfold I; rw [Nat.card_Ico]; omega
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_coe,hcount,
    Fintype.card_bool,nsmul_eq_mul,Real.exp_neg,two_mul,Real.exp_add,dyadicLogScale_exp,budget]
  push_cast
  rw [div_pow,one_pow]
  exact le_of_eq (by field_simp)

theorem uniform_shallow : UniformShallow := by
  intro V hv δ hd η hη
  obtain ⟨K,hK,h⟩ := stage_shallow_dyadic hv hd
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop N,
    uniform_late_visit (Ω := Path) (fun b => mul_nonneg hK.le (budget_pos b).le)
      (budget_summable.mul_left K) hη] with m hm hu
  intro h L hp s hs
  letI := unit_probability hp s
  apply hu
  exact fun b hb => hN b (hm.trans hb) _ ⟨h,L,s,hp,hs,rfl⟩

theorem example_three_of_central (hc : UniformCentral) : ExampleThree :=
  example_three_of_regions uniform_shallow hc

end KacChapterSeven
