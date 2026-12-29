import KacChapterSeven.PrefixBounds

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def rowExponent (A : ℝ) (n : ℕ) := (A+5)*Real.log n

theorem row_union {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 3 ≤ n) (A : ℝ)
    (E : ℕ → ℕ → ℝ → Set Ω)
    (he : ∀ i ≤ n, ∀ j ≤ n, ∀ σ : ℝ, |σ| = 1 →
      P.real (E i j σ) ≤ 2*Real.exp (-rowExponent A n)) :
    P.real {w | ∃ i ≤ n, ∃ j ≤ n, ∃ σ : ℝ, |σ| = 1 ∧ w ∈ E i j σ} ≤ (n:ℝ)^(-A) := by
  let s := (Finset.range (n+1) ×ˢ Finset.range (n+1)) ×ˢ ({1,-1}:Finset ℝ)
  let f (p : (ℕ × ℕ) × ℝ) := E p.1.1 p.1.2 p.2
  apply le_trans (b:=P.real (⋃ p ∈ s, f p))
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro w ⟨i,hi,j,hj,σ,hσ,hw⟩
    have hs : σ = 1 ∨ σ = -1 := (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hσ
    exact mem_iUnion₂.mpr ⟨((i,j),σ),by simpa [s,hi,hj] using hs,hw⟩
  apply (measureReal_biUnion_finset_le _ _).trans
  apply (Finset.sum_le_card_nsmul _ _ (2*Real.exp (-rowExponent A n)) ?_).trans
  · simp only [s,Finset.card_product,Finset.card_range,Finset.card_insert_of_notMem
      (show (1:ℝ) ∉ ({-1}:Finset ℝ) by norm_num),Finset.card_singleton,nsmul_eq_mul]
    have h : (3:ℝ) ≤ n := by exact_mod_cast hn
    have hn' : (0:ℝ) < n := by linarith
    push_cast
    rw [Real.rpow_def_of_pos hn',rowExponent,
      show -((A+5)*Real.log n) = Real.log n * (-A) + -(↑(5:ℕ)*Real.log n) by push_cast; ring,
      Real.exp_add,Real.exp_neg,Real.exp_nat_mul,Real.exp_log hn']
    have h₁ : ((n:ℝ)+1)^2 ≤ (2*n)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) h 3
    field_simp
    nlinarith only [h₁,mul_le_mul_of_nonneg_right h₂ (sq_nonneg (n:ℝ)),sq_nonneg (n:ℝ)]
  · rintro ⟨⟨i,j⟩,σ⟩ hp
    simp [s] at hp
    exact he _ hp.1.1 _ hp.1.2 σ (by rcases hp.2 with h | h <;> simp [h])

end KacChapterSeven
