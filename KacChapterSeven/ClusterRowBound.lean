import KacChapterSeven.PrefixUnion

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def clusterRowSize (m b : Path) (k j : ℕ) :=
  sd m b k * (√((j:ℝ)+1)+√(m (firstLayer k)))

def clusterRowFailure (m b : Path) (A : ℝ) (n : ℕ) :=
  {w : MarkTable | ∃ k ≤ n, ∃ u ≤ n, ∃ σ : ℝ, |σ| = 1 ∧
    2*clusterRowSize m b k u*(rowExponent A n+1) ≤
      |∑ j ∈ Finset.range (u+1), σ^j*clusterPrefix b k (w j)|}

theorem cluster_row_tail {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (A : ℝ) {n : ℕ} (hn : 3 ≤ n) :
    (tableLaw m).real (clusterRowFailure m b A n) ≤ (n:ℝ)^(-A) := by
  have hm := all_scales hp (by linarith)
  letI := table_probability hm
  refine row_union hn A (fun k u σ => {w : MarkTable |
    2*clusterRowSize m b k u*(rowExponent A n+1) ≤
      |∑ j ∈ Finset.range (u+1), σ^j*clusterPrefix b k (w j)|}) ?_
  intro k _ u _ σ hσ
  have h₀ : 0 < sd m b k := by linarith only [sd_large hm b k]
  have hd : 0 < clusterRowSize m b k u := by unfold clusterRowSize; positivity
  let r := fun _ : ℕ => firstLayer k
  let s := Finset.range (u+1)
  have hb : ∀ j ∈ s, ∀ i < r j, |b i| ≤ clusterRowSize m b k u := by
    intro j _ i hi
    apply (prefix_amplitude hm b hi).trans
    apply mul_le_mul_of_nonneg_left _ h₀.le
    exact le_add_of_nonneg_of_le (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (sixty_mono hp hL hi.le))
  have hv : rowVariance m b r s ≤ clusterRowSize m b k u^2 := by
    apply (row_variance_bound (b:=b) (R:=firstLayer k) hm (r:=r) (s:=s) (fun _ _ => le_rfl)).trans
    apply pow_le_pow_left₀ (mul_nonneg h₀.le (Real.sqrt_nonneg _))
    apply mul_le_mul_of_nonneg_left _ h₀.le
    simp only [s,Finset.card_range,Nat.cast_add,Nat.cast_one]
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hc : ∀ j : ℕ, |σ^j| = 1 := fun _ => by rw [abs_pow,hσ,one_pow]
  have h := row_deviation hm hc hd hb hv (rowExponent A n)
  simpa only [rowMean,r,truncatedMean_zero hp hm,mul_zero,Finset.sum_const_zero,sub_zero] using h

theorem cluster_row_prefix {m b : Path} {n k u : ℕ} {A σ : ℝ} {w : MarkTable}
    (hw : w ∉ clusterRowFailure m b A n) (hk : k ≤ n) (hu : u ≤ n) (hσ : |σ| = 1) :
    |∑ j ∈ Finset.range (u+1), σ^j*clusterPrefix b k (w j)| <
      2*clusterRowSize m b k u*(rowExponent A n+1) :=
  not_le.mp fun h => hw ⟨k,hk,u,hu,σ,hσ,h⟩

end KacChapterSeven
