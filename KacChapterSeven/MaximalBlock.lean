import KacChapterSeven.CrossingEnergy

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacSecondMomentLimitSet

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ}

/-- Kolmogorov's L² maximal inequality. No distributional hypothesis
beyond independence, centring and finite second moments is needed. -/
theorem maximal_prefix_energy (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (h2 : ∀ i, MemLp (X i) 2 P) (h0 : ∀ i, (∫ ω, X i ω ∂P) = 0)
    {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    P.real {ω | ∃ k ≤ N, t ≤ |realPrefixSum X k ω|} * t^2 ≤
      ∑ i ∈ Finset.range N, ∫ ω, (X i ω)^2 ∂P := by
  classical
  let E (j : Fin (N+1)) := firstRealPrefixCrossing X t j.val
  let F (ω : Ω) := realPrefixSum X N ω ^ 2
  have hf : Integrable F P := (memLp_finset_sum _ fun i _ => h2 i).integrable_sq
  have he (j : Fin (N+1)) : MeasurableSet (E j) :=
    measurableSet_firstRealPrefixCrossing hm t j.val
  have hc : {ω | ∃ k ≤ N, t ≤ |realPrefixSum X k ω|} ⊆ ⋃ j, E j := by
    rintro ω ⟨k,hk,hx⟩
    have h : ∃ a, t ≤ |realPrefixSum X a ω| := ⟨k,hx⟩
    exact mem_iUnion.mpr ⟨⟨Nat.find h,Nat.lt_succ_of_le ((Nat.find_min' h hx).trans hk)⟩,
      Nat.find_spec h,fun i h' => lt_of_not_ge (Nat.find_min h h')⟩
  have hle (ω : Ω) : ∑ j : Fin (N+1), (E j).indicator F ω ≤ F ω := by
    by_cases h : ∃ j, ω ∈ E j
    · obtain ⟨j,hj⟩ := h
      rw [Finset.sum_eq_single j,indicator_of_mem hj]
      · intro i _ hij
        exact indicator_of_notMem (fun hi' => hij (Fin.ext (first_real_prefix_crossing_unique hi' hj))) _
      · simp
    · simp only [indicator_of_notMem (fun hh => h ⟨_,hh⟩),Finset.sum_const_zero]
      exact sq_nonneg _
  have hsum := integral_mono (integrable_finset_sum _ (fun j _ => hf.indicator (he j))) hf hle
  rw [integral_finset_sum _ (fun j _ => hf.indicator (he j))] at hsum
  calc
    _ ≤ (∑ j, P.real (E j)) * t^2 :=
      mul_le_mul_of_nonneg_right ((measureReal_mono hc).trans (measureReal_iUnion_fintype_le _))
        (sq_nonneg t)
    _ ≤ ∑ j, ∫ ω, (E j).indicator F ω ∂P := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => crossing_energy hm hi h2 h0 ht (Nat.le_of_lt_succ j.isLt)
    _ ≤ ∫ ω, F ω ∂P := hsum
    _ = _ := finite_projection hi h2 _ (fun i _ => h0 i)

def signEvent (X : ℕ → Ω → ℝ) (N : ℕ) (t σ : ℝ) : Set Ω :=
  {ω | ∃ k ≤ N, t ≤ |∑ i ∈ Finset.range k, σ^i * X i ω|}

theorem signed_prefix_energy (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (h2 : ∀ i, MemLp (X i) 2 P) (h0 : ∀ i, (∫ ω, X i ω ∂P) = 0)
    {t σ : ℝ} (ht : 0 ≤ t) (hs : |σ| = 1) (N : ℕ) :
    P.real (signEvent X N t σ) * t^2 ≤ ∑ i ∈ Finset.range N, ∫ ω, (X i ω)^2 ∂P := by
  let Y := fun (i : ℕ) ω => σ^i * X i ω
  have hm' (i) : Measurable (Y i) := (hm i).const_mul _
  have hi' : iIndepFun Y P := hi.comp (fun i x => σ^i * x) (fun i => by fun_prop)
  have h2' (i) : MemLp (Y i) 2 P := (h2 i).const_mul _
  have h0' (i) : (∫ ω, Y i ω ∂P) = 0 := by simp [Y,integral_const_mul,h0]
  refine (maximal_prefix_energy hm' hi' h2' h0' ht N).trans_eq ?_
  have hs' : σ^2 = 1 := by rw [← sq_abs, hs]; norm_num
  simp_rw [Y,mul_pow,show ∀ i : ℕ, (σ^i)^2 = 1 from fun i => by
    rw [← pow_mul,mul_comm,pow_mul,hs',one_pow],one_mul]

end KacChapterSeven
