import KacChapterSeven.RareInterval
import KacLimitSet2611.GaussianPowerBlockCoupling

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem independent_all_miss {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure X} [IsProbabilityMeasure ν]
    {G : ℕ → Ω → X} (hG : iIndepFun G μ) (hg : ∀ i, MeasurePreserving (G i) μ ν)
    (B : ℕ) (A : ℕ → Set X) (hA : ∀ i, MeasurableSet (A i))
    {p : ℝ} (hp : ∀ i, p ≤ ν.real (A i)) :
    μ.real (⋂ i ∈ Finset.range B, G i ⁻¹' (A i)ᶜ) ≤ Real.exp (-(B:ℝ)*p) := by
  rw [Measure.real,hG.measure_inter_preimage_eq_mul (Finset.range B)
    (sets := fun i => (A i)ᶜ) (fun i _ => (hA i).compl), ENNReal.toReal_prod,
    neg_mul,←mul_neg,Real.exp_nat_mul,← Finset.card_range B,← Finset.prod_const,Finset.card_range]
  apply Finset.prod_le_prod (fun i _ => ENNReal.toReal_nonneg)
  intro i _
  change μ.real (G i ⁻¹' (A i)ᶜ) ≤ _
  rw [(hg i).measureReal_preimage ((hA i).compl.nullMeasurableSet),measureReal_compl (hA i),
    probReal_univ]
  exact (sub_le_sub_left (hp i) 1).trans (Real.one_sub_le_exp_neg p)

def trialStart (K M j : ℕ) := K+2*M*j
def trialEnd (K M j : ℕ) := K+2*M*(j+1)
def trialDegree (K M j : ℕ) (i : Fin M) := trialStart K M j + M + i.val

theorem trial_disjoint (K M : ℕ) : Pairwise fun i j =>
    Disjoint (Ioc (trialStart K M i:ℤ) (trialEnd K M i:ℤ))
      (Ioc (trialStart K M j:ℤ) (trialEnd K M j:ℤ)) := by
  have h {i j : ℕ} (hij : i < j) : (trialEnd K M i:ℤ) ≤ trialStart K M j :=
    Int.ofNat_le.mpr (Nat.add_le_add_left (Nat.mul_le_mul_left _ hij) _)
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h'|h'
  · exact (hi.2.trans (h h')).not_gt hj.1
  · exact (hj.2.trans (h h')).not_gt hi.1

theorem trialDegree_range (K M j : ℕ) (i : Fin M) :
    K ≤ trialDegree K M j i ∧ trialDegree K M j i < trialEnd K M j := by
  unfold trialDegree trialEnd trialStart
  rw [Nat.mul_succ]
  omega

def trialRow (K M : ℕ) :=
  gaussianDegreeBlockCoefficients (fun j => trialStart K M j) (fun j => trialEnd K M j)

end KacChapterSeven
