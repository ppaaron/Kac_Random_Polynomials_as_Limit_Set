import KacChapterSeven.GroupLogRoots

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def lossFactor (p x : ℝ) := (x-p)/(1+p)

def groupWeight {ι : Type} (S : Finset ι) (p : ι → ℝ) (x : ℝ) :=
  ∏ i ∈ S, lossFactor (p i) x

def filterPath {ι : Type} (m : ℝ) (S : Finset ι) (p : ι → ℝ) (x : Path) :=
  fun j : ℕ => groupWeight S p (j/m) * x j

def orderedZeros (x : Path) (n d : ℕ) (a b : ℝ) :=
  ∃ u : Fin d → ℝ, StrictMono u ∧ (∀ i, u i ∈ Icc a b) ∧ ∀ i, kacLogCoordinateEval x n (u i) = 0

theorem filter_step (m p : ℝ) (hm : 0 < m) (x : Path) (n : ℕ) (t : ℝ) :
    kacLogCoordinateEval (logEulerDeleteCoefficient (m*p) x) n t = 0 →
    kacLogCoordinateEval (fun j => lossFactor p (j/m) * x j) n t = 0 := by
  rw [kacLogCoordinateEval_eq_exp_sum,kacLogCoordinateEval_eq_exp_sum]
  intro h
  have he : (∑ j ∈ Finset.range (n+1), lossFactor p (j/m) * x j * Real.exp (-t*j)) =
      (∑ j ∈ Finset.range (n+1), logEulerDeleteCoefficient (m*p) x j * Real.exp (-t*j)) /
        (m*(1+p)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro j _
    unfold lossFactor logEulerDeleteCoefficient
    rw [div_sub' hm.ne']
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he,h,zero_div]

theorem filtered_zeros {ι : Type} (S : Finset ι) (p : ι → ℝ) {m : ℝ} (hm : 0 < m)
    {x : Path} {n d : ℕ} {a b : ℝ} (h : orderedZeros x n d a b) (hc : S.card ≤ d) :
    orderedZeros (filterPath m S p x) n (d-S.card) a b := by
  classical
  induction S using Finset.induction_on with
  | empty => unfold filterPath; simpa [groupWeight] using h
  | @insert i S hi ih =>
    have hCard : (insert i S).card = S.card + 1 := Finset.card_insert_of_notMem hi
    obtain ⟨u,hu,hui,huz⟩ := ih (by omega)
    have he : d-S.card = (d-(insert i S).card)+1 := by omega
    let u' (j : Fin ((d-(insert i S).card)+1)) := u (Fin.cast he.symm j)
    have hu' : StrictMono u' := fun _ _ hij => hu (by exact hij)
    have hD (t : ℝ) (_ : t ∈ Icc a b) := hasDerivAt_exp_mul_kacLogCoordinateEval
      (m*p i) (filterPath m S p x) n t
    obtain ⟨v,hv,hvi,hvz⟩ := exists_ordered_local_derivative_zeros hD hu'
      (fun j => hui (Fin.cast he.symm j))
      (fun j => by dsimp only [u']; rw [huz,mul_zero])
    refine ⟨v,hv,hvi,?_⟩
    intro j
    have hf := filter_step m (p i) hm (filterPath m S p x) n (v j)
      ((mul_eq_zero.mp (hvz j)).resolve_left (neg_ne_zero.mpr (Real.exp_ne_zero _)))
    unfold filterPath
    simpa only [filterPath,groupWeight,Finset.prod_insert hi,mul_assoc] using hf

end KacChapterSeven
