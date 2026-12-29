import KacChapterSeven.ScaleGrowth

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def localCut (m : Path) (j : ℕ) := layerCut m ((j:ℝ)+1)
def localCoeff (m b : Path) (j : ℕ) := truncatedCoeff b (localCut m j)

def localBlock (J u : ℕ) := Finset.Ico (J-1) u
def localSize (m b : Path) (J : ℕ) := scaleSD m b (2*J) * √(J:ℝ)

theorem localBlock_limits {J u j : ℕ} (hu : u < 2*J) (hj : j ∈ localBlock J u) :
    (J:ℝ) ≤ (j:ℝ)+1 ∧ (j:ℝ)+1 ≤ 2*J := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hj
  exact ⟨by exact_mod_cast (show J ≤ j+1 by omega),
    by exact_mod_cast (show j+1 ≤ 2*J by omega)⟩

theorem localBlock_length {J u : ℕ} (hu : u < 2*J) :
    (localBlock J u).card ≤ J := by
  rw [localBlock,Nat.card_Ico]
  omega

variable {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L)
include hp hL

theorem local_amplitude {J u : ℕ} (hu : u < 2*J) :
    ∀ j ∈ localBlock J u, ∀ i < localCut m j, |b i| ≤ 2*localSize m b J := by
  intro j hj i hi
  have hm := all_scales hp (by linarith)
  have h := (localBlock_limits hu hj).2
  have hi' := ((lt_layerCut hp hL).mp hi).trans h
  have ht : √(m i) ≤ 2*√(J:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by linarith [Nat.cast_nonneg (α:=ℝ) J]⟩
  rw [localSize,mul_left_comm]
  exact (prefix_amplitude hm b ((lt_layerCut hp hL).mpr hi')).trans
    (mul_le_mul_of_nonneg_left ht (scaleSD_pos hm _ _).le)

theorem local_variance {J u : ℕ} (hu : u < 2*J) :
    rowVariance m b (localCut m) (localBlock J u) ≤ (2*localSize m b J)^2 := by
  have hm := all_scales hp (by linarith)
  have hs := scaleSD_pos hm b (2*J)
  apply (row_variance_bound hm (b:=b) (r:=localCut m) (s:=localBlock J u)
    (fun j hj => layerCut_mono hp hL (localBlock_limits hu hj).2)).trans
  apply pow_le_pow_left₀ (mul_nonneg hs.le (Real.sqrt_nonneg _))
  apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (Nat.cast_le.mpr (localBlock_length hu) : ((localBlock J u).card:ℝ) ≤ J)) hs.le).trans
  change localSize m b J ≤ _
  exact le_mul_of_one_le_left (mul_nonneg hs.le (Real.sqrt_nonneg _)) (by norm_num)

theorem local_drift {J u : ℕ} (hu : u < 2*J) {c : Path} (hc : ∀ j, |c j| = 1) :
    |rowMean m b c (localCut m) (localBlock J u)| ≤ 40 * localSize m b J := by
  have hm := all_scales hp (by linarith)
  have hs := scaleSD_pos hm b (2*J)
  have hj' : 0 < J := by omega
  have hh : 0 < √(J:ℝ) := by positivity
  apply le_of_mul_le_mul_right _ hh
  rw [rowMean,localSize,mul_assoc 40]
  apply (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hh.le).trans
  rw [Finset.sum_mul]
  apply (Finset.sum_le_card_nsmul _ _ (40 * scaleSD m b (2*J)) ?_).trans
  · rw [nsmul_eq_mul]
    have h : ((localBlock J u).card:ℝ) ≤ J := Nat.cast_le.mpr (localBlock_length hu)
    rw [mul_assoc (scaleSD m b _),Real.mul_self_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h hs.le]
  · intro j hj
    rw [abs_mul,hc,one_mul]
    obtain ⟨h₁,h₂⟩ := localBlock_limits hu hj
    apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₁) (abs_nonneg _)).trans
    exact (drift_bound hp hL _).trans
      (mul_le_mul_of_nonneg_left (scaleSD_mono hp hL h₂) (by norm_num))

end KacChapterSeven
