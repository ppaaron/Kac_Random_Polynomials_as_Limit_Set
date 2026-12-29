import KacChapterSeven.MaximalBlock

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The event A(m) > λ of Lemma 5.3, with prefix length k instead of last index k-1. -/
def blockFailure (X G : ℕ → Ω → ℝ) (m : ℕ) (a : ℝ) : Set Ω :=
  {ω | ∃ σ : ℝ, |σ| = 1 ∧ ∃ k ≤ m, a * √m < |∑ i ∈ Finset.range k, σ^i * (X i ω - G i ω)|}

omit [MeasurableSpace Ω] in
theorem transfer_subset (X Y G : ℕ → Ω → ℝ) (m : ℕ) (a : ℝ) :
    blockFailure Y G m a ⊆ blockFailure X G m (a/2) ∪
      (signEvent (Y - X) m (a/2 * √m) 1 ∪ signEvent (Y - X) m (a/2 * √m) (-1)) := by
  rintro ω ⟨σ,hσ,k,hk,hb⟩
  by_cases h : ω ∈ blockFailure X G m (a/2)
  · exact Or.inl h
  right
  have hx : |∑ i ∈ Finset.range k, σ^i * (X i ω - G i ω)| ≤ a/2 * √m :=
    le_of_not_gt fun hv => h ⟨σ,hσ,k,hk,hv⟩
  have he : (∑ i ∈ Finset.range k, σ^i * (Y i ω - G i ω)) =
      (∑ i ∈ Finset.range k, σ^i * (X i ω - G i ω)) +
      ∑ i ∈ Finset.range k, σ^i * (Y - X) i ω := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
  rw [he] at hb
  have hy : ω ∈ signEvent (Y-X) m (a/2 * √m) σ :=
    ⟨k,hk,by linarith only [hb.trans_le (abs_add_le _ _),hx]⟩
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hσ with rfl|rfl
  · exact Or.inl hy
  · exact Or.inr hy

theorem single_sign_tail {X : ℕ → Ω → ℝ} {a h σ : ℝ} (ha : 0 < a)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (h2 : ∀ i, MemLp (X i) 2 P)
    (h0 : ∀ i, (∫ ω, X i ω ∂P) = 0) (hv : ∀ i, (∫ ω, (X i ω)^2 ∂P) ≤ h)
    {m : ℕ} (hN : 0 < m) (hs : |σ| = 1) :
    P.real (signEvent X m (a/2 * √m) σ) ≤ 4*h/a^2 := by
  have ht := signed_prefix_energy hm hi h2 h0 (by positivity : 0 ≤ a/2 * √m) hs m
  have hh : ∑ i ∈ Finset.range m, ∫ ω, (X i ω)^2 ∂P ≤ m*h :=
    (Finset.sum_le_sum (s := Finset.range m) fun i _ => hv i).trans_eq (by simp)
  rw [mul_pow,Real.sq_sqrt (by positivity)] at ht
  rw [le_div_iff₀ (by positivity : 0 < a^2)]
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hN : (0:ℝ) < m)
  linarith only [ht,hh]

/-- The bound in Section 7.3, improved from 32 to 8 by the first-crossing
argument. The variables X and G need not be independent of one another. -/
theorem block_transfer {X Y G : ℕ → Ω → ℝ} {a h : ℝ} (ha : 0 < a)
    (hm : ∀ i, Measurable ((Y-X) i)) (hi : iIndepFun (Y-X) P)
    (h2 : ∀ i, MemLp ((Y-X) i) 2 P) (h0 : ∀ i, (∫ ω, (Y-X) i ω ∂P) = 0)
    (hv : ∀ i, (∫ ω, ((Y-X) i ω)^2 ∂P) ≤ h) {m : ℕ} (hN : 0 < m) :
    P.real (blockFailure Y G m a) ≤ P.real (blockFailure X G m (a/2)) + 8*h/a^2 := by
  refine (measureReal_mono (transfer_subset X Y G m a)).trans ((measureReal_union_le _ _).trans ?_)
  apply add_le_add_right
  apply (measureReal_union_le _ _).trans
  have hp := single_sign_tail ha hm hi h2 h0 hv hN (by norm_num : |(1:ℝ)| = 1)
  have hn := single_sign_tail ha hm hi h2 h0 hv hN (by norm_num : |(-1:ℝ)| = 1)
  exact (add_le_add hp hn).trans_eq (by ring)

theorem block_transfer_budget {X Y G : ℕ → Ω → ℝ} {a h q : ℝ} (ha : 0 < a)
    (hm : ∀ i, Measurable ((Y-X) i)) (hi : iIndepFun (Y-X) P)
    (h2 : ∀ i, MemLp ((Y-X) i) 2 P) (h0 : ∀ i, (∫ ω, (Y-X) i ω ∂P) = 0)
    (hv : ∀ i, (∫ ω, ((Y-X) i ω)^2 ∂P) ≤ h) {m : ℕ} (hN : 0 < m)
    (hprev : P.real (blockFailure X G m (a/2)) ≤ q/2) (hsmall : h ≤ q*a^2/64) (hq : 0 < q) :
    P.real (blockFailure Y G m a) ≤ q := by
  apply (block_transfer ha hm hi h2 h0 hv hN).trans
  refine (add_le_add hprev (show 8*h/a^2 ≤ q/2 from ?_)).trans_eq (by ring)
  rw [div_le_iff₀ (by positivity : 0 < a^2)]
  linarith only [hsmall,mul_pos hq (sq_pos_of_pos ha)]

end KacChapterSeven
