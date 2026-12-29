import KacChapterSeven.GapTruncation
import KacChapterSeven.ClusterRowBound

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def leftCut (L H : ℝ) (k : ℕ) := ⌊Real.exp (gapStart L k+H/2)⌋₊
def rightCut (L H : ℝ) (n k : ℕ) := ⌊Real.exp (clipRight L n k-H/2)⌋₊

def leftWeight (L H : ℝ) (k : ℕ) := Real.exp (gapStart L k/2+H/4)

theorem length_weight {L H : ℝ} {k t : ℕ} (ht : t ≤ leftCut L H k) :
    √(t:ℝ) ≤ leftWeight L H k := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨(Real.exp_pos _).le,?_⟩
  rw [leftWeight,sq,←Real.exp_add,show gapStart L k/2+H/4+(gapStart L k/2+H/4) =
    gapStart L k+H/2 by ring]
  exact (Nat.cast_le.mpr ht).trans (Nat.floor_le (Real.exp_pos _).le)

theorem early_prefix_bound {m b : Path} {L H : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hH : 0 ≤ H) {k t : ℕ} (ht : t ≤ leftCut L H k)
    {σ : ℝ} (hσ : |σ| = 1) (u : ℝ) :
    (tableLaw m).real {w | 2*leftWeight L H k*(u+1) ≤
      |∑ j ∈ Finset.range t, σ^j * gapVar m b k (w j)|} ≤ 2*Real.exp (-u) := by
  have hm := all_scales hp (by linarith)
  letI := table_probability hm
  have hd : 0 < sd m b (k+1) := by linarith only [sd_large hm b (k+1)]
  let D := sd m b (k+1)*leftWeight L H k
  let r := fun _ : ℕ => firstLayer (k+1)
  let s := Finset.range t
  have hD : 0 < D := mul_pos hd (Real.exp_pos _)
  have hb : ∀ j ∈ s, ∀ i < r j, |b i| ≤ D := by
    intro j _ i hi
    exact (prefix_size hp hL k hi).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) hd.le)
  have hv : rowVariance m b r s ≤ D^2 := by
    apply (row_variance_bound (b:=b) (R:=firstLayer (k+1)) hm (r:=r) (s:=s) (fun _ _ => le_rfl)).trans
    apply pow_le_pow_left₀ (mul_nonneg hd.le (Real.sqrt_nonneg _))
    apply mul_le_mul_of_nonneg_left _ hd.le
    simpa only [s,Finset.card_range] using length_weight ht
  have hc : ∀ j : ℕ, |σ^j| = 1 := fun _ => by rw [abs_pow,hσ,one_pow]
  have h := row_deviation hm hc hD hb hv u
  simp only [rowMean,r,truncatedMean_zero hp hm,mul_zero,Finset.sum_const_zero,sub_zero] at h
  refine (measureReal_mono ?_).trans h
  intro w hw
  simp only [mem_setOf_eq,gapVar,←mul_div_assoc,←Finset.sum_div,abs_div,abs_of_pos hd,
    le_div_iff₀ hd] at hw
  change 2*(sd m b (k+1)*leftWeight L H k)*(u+1) ≤
      |∑ j ∈ Finset.range t, σ^j * clusterPrefix b (k+1) (w j)|
  linarith only [hw]

end KacChapterSeven
