import KacChapterSeven.OmittedTerms

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 Polynomial

def kernelSum (w L s : ℝ) (P : ℝ[X]) (n : ℕ) (x : Path) :=
  ∑ j ∈ Finset.range (n+1), kernelVal P L s (j/w)*x j

def prefixTerms (b : Path) (σ : ℝ) (v : MarkTable) (a : ℕ) : Path :=
  fun j => σ^j * truncatedCoeff b a (v j)

theorem kernel_eq (w L s : ℝ) (P : ℝ[X]) (n : ℕ) (x : Path) :
    groupEval w L (polyPath w P x) n s = kernelSum w L s P n x := by
  unfold groupEval kernelSum
  apply Finset.sum_congr rfl
  intro j _
  unfold polyPath kernelVal
  rw [neg_mul,neg_mul,mul_right_comm]

theorem sampled_eval (w L s : ℝ) (P : ℝ[X]) (b : Path) (σ : ℝ) (n : ℕ)
    (z : GapWorld) (hv : validMarks (byLayer (sampledTable L n z))) (I : Finset ℕ) :
    (∑ p ∈ sampledSites L n I z, siteEval w L s P b σ (sampledTable L n z) p) =
      ∑ j ∈ Finset.range (n+1), kernelVal P L s (j/w) *
        (σ^j * ∑ l ∈ I, Z b l (sampledTable L n z j).2) := by
  let v := sampledTable L n z
  rw [sampledSites,occupied,Finset.sum_filter,Finset.sum_product,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  have he : flagAt (l,j) v = 0 ∨ flagAt (l,j) v = 1 := (hv l j).1
  change (if flagAt (l,j) v = 1 then siteEval w L s P b σ v (l,j) else 0) =
    kernelVal P L s (j/w) * (σ^j * Z b l (v j).2)
  rw [show Z b l (v j).2 = b l * flagAt (l,j) v * amplitudeAt (l,j) v from rfl]
  rcases he with h|h
  · simp [h]
  rw [if_pos h,h,siteEval,signedTerm,sitePosition]
  ring

variable {m b : Path} {L : ℝ} {M n k i r₀ r l : ℕ} {z : GapWorld}
  (h : ErrorSetup m b L M n k i r₀ r)

include h

theorem ErrorSetup.truncate (hz : GroupSample m b L n z) {j : ℕ} (hj : j ≤ n) :
    gapPoints L n b z j = truncatedCoeff b (groupCutoff L n) (sampledTable L n z j) := by
  apply completeMarks_agree b (10*gapHorizon L n)
  intro l hl
  rcases (hz.spliced l j).1 with hu|hu
  · exact hu
  exact ((groupCutoff_active h.par h.scale.large h.scale.degree hz.spliced hz.lead hj hu).not_ge hl).elim

theorem ErrorSetup.expand {a : ℕ} (ha : a ≤ groupCutoff L n)
    (hz : GroupSample m b L n z) (P : ℝ[X]) (σ s : ℝ) :
    kernelSum (m i) L s P n (fun j => σ^j*gapPoints L n b z j) =
      kernelSum (m i) L s P n (prefixTerms b σ (sampledTable L n z) a) +
      ∑ p ∈ sampledSites L n (Finset.Ico a (groupCutoff L n)) z,
        siteEval (m i) L s P b σ (sampledTable L n z) p := by
  rw [sampled_eval _ _ _ _ _ _ _ _ hz.spliced]
  unfold kernelSum
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  dsimp only [prefixTerms,truncatedCoeff]
  rw [h.truncate hz (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),truncatedCoeff,←Finset.sum_range_add_sum_Ico _ ha]
  ring

end KacChapterSeven
