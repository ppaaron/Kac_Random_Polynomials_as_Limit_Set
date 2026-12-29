import KacChapterSeven.LocalRow

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def localAllowance (L A : ℝ) (n : ℕ) (m b : Path) (J : ℕ) :=
  (4*(rowExponent A n+1)+40)*(scaleSD m b J*Real.exp (L+1)*√(J:ℝ))

def localFailure (L A : ℝ) (n : ℕ) (m b : Path) :=
  {w : MarkTable | ∃ J ≤ n+1, ∃ u ≤ n+1, ∃ σ : ℝ, |σ| = 1 ∧ J ≤ u ∧ u < 2*J ∧
    localAllowance L A n m b J ≤
      |∑ j ∈ localBlock J u, σ^j*localCoeff m b j (w j)|}

theorem local_tail {m b : Path} {L A : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hA : 0 ≤ A) {n : ℕ} (hn : 3 ≤ n) :
    (tableLaw m).real (localFailure L A n m b) ≤ (n:ℝ)^(-A) := by
  have hm := all_scales hp (by linarith)
  letI := table_probability hm
  let E (a d : ℕ) (σ : ℝ) := {w : MarkTable | a+1 ≤ d+1 ∧ d+1 < 2*(a+1) ∧
    localAllowance L A n m b (a+1) ≤
      |∑ j ∈ localBlock (a+1) (d+1), σ^j*localCoeff m b j (w j)|}
  apply le_trans (b:=(tableLaw m).real
    {w | ∃ a ≤ n, ∃ d ≤ n, ∃ σ : ℝ, |σ| = 1 ∧ w ∈ E a d σ})
  · refine measureReal_mono ?_
    rintro w ⟨J,hJ,u,hu,σ,hσ,h₁,h₂,hw⟩
    obtain _|a := J
    · omega
    obtain _|d := u
    · omega
    exact ⟨a,by omega,d,by omega,σ,hσ,h₁,h₂,hw⟩
  apply row_union hn A E
  intro a _ d _ σ hσ
  let c : Path := fun j => σ^j
  let J := a+1
  let u := d+1
  have hc : ∀ j, |c j| = 1 := fun j => by rw [show c j = σ^j by rfl,abs_pow,hσ,one_pow]
  by_cases hu : u < 2*J
  · have hs := scaleSD_pos hm b (2*J)
    have hd : 0 < 2*localSize m b J := by unfold localSize; have : 0 < J := Nat.succ_pos _; positivity
    apply le_trans _ (row_deviation hm hc hd (local_amplitude hp hL hu)
      (local_variance hp hL hu) (rowExponent A n))
    refine measureReal_mono ?_
    rintro w ⟨_,_,hw⟩
    let X := rowSum b c (localCut m) (localBlock J u) w
    let Y := rowMean m b c (localCut m) (localBlock J u)
    change localAllowance L A n m b J ≤ |X| at hw
    have hY : |Y| ≤ 40*localSize m b J := local_drift hp hL hu hc
    have ht : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have ht' : 0 ≤ rowExponent A n := by unfold rowExponent; positivity
    have hl : (4*(rowExponent A n+1)+40)*localSize m b J ≤ localAllowance L A n m b J :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (scaleSD_near hp hL (show 2*(J:ℝ) ≤ J*60 by linarith [Nat.cast_nonneg (α:=ℝ) J]))
        (Real.sqrt_nonneg _)) (by positivity)
    have hh := abs_sub_le X Y 0
    rw [sub_zero,sub_zero] at hh
    change _ ≤ |X-Y|
    linarith only [hw,hY,hl,hh]
  · have he : E a d σ = ∅ := eq_empty_of_forall_notMem fun _ h => hu h.2.1
    rw [he,measureReal_empty]
    positivity

end KacChapterSeven
