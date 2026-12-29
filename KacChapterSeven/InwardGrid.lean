import KacChapterSeven.ValueGrid

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def jetTolerance (K : ℕ) := 1 / ((K:ℝ)+1)^12

def gridEvent (a : ℝ) (K : ℕ) : Set Path :=
  {ξ | ∃ j, |kacEval ξ K (unitGridPoint a ((K+1)^10) j)| ≤ 3 * jetTolerance K}

theorem jetTolerance_pos (K : ℕ) : 0 < jetTolerance K := by unfold jetTolerance; positivity

theorem grid_probability {ν : Measure ℝ} [IsProbabilityMeasure ν] (hv : IntervalDensity ν)
    (a : ℝ) (K : ℕ) :
    (iidCoefficientMeasure ν).real (gridEvent a K) ≤ 18 / ((K:ℝ)+1)^2 := by
  let m := (K+1)^10
  let E (j : Fin (m+2)) := {ξ : Path | |kacEval ξ K (unitGridPoint a m j)| ≤ 3*jetTolerance K}
  have he (j : Fin (m+2)) : (iidCoefficientMeasure ν).real (E j) ≤ 2 * (3 * jetTolerance K) :=
    evaluation_small hv K _ (mul_nonneg (by norm_num) (jetTolerance_pos _).le)
  rw [show gridEvent a K = ⋃ j, E j by ext ξ; simp [gridEvent,E,m]]
  apply (measureReal_iUnion_fintype_le E).trans
  apply (Finset.sum_le_sum (s := Finset.univ) fun j _ => he j).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,jetTolerance]
  dsimp only [m]
  push_cast
  have h := one_le_pow₀ (show 1 ≤ (K:ℝ)+1 by simp) (n := 10)
  field_simp
  linarith only [h]

theorem avoids_small_jet {K : ℕ} {ξ : Path} (hξ : ∀ i ≤ K, |ξ i| ≤ ((K:ℝ)+1)^3)
    (hleft : ξ ∉ gridEvent (-1) K) (hright : ξ ∉ gridEvent 0 K)
    {x : ℝ} (hx : |x| ≤ 1) (hf : |kacEval ξ K x| ≤ jetTolerance K) :
    jetTolerance K ≤ |deriv (kacEval ξ K) x| := by
  by_contra! h
  have hg (a : ℝ) (ha : -1 ≤ a) (ha' : a ≤ 0) (hx' : x ∈ Icc a (a+1)) : ξ ∈ gridEvent a K := by
    let R := (K:ℝ)+1
    have hR : 1 ≤ R := by unfold R; simp
    have hR' : 0 < R := zero_lt_one.trans_le hR
    have ht : R^3 * R^3 ≤ jetTolerance K * (((↑((K+1)^10 : ℕ)):ℝ)+1)^2 := by
      push_cast
      change R^3 * R^3 ≤ 1 / R^12 * (R^10+1)^2
      refine le_trans (b := (1 / R^12) * (R^10)^2) ?_
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity))
      field_simp
      exact one_le_pow₀ hR
    refine value_grid_of_small_jet (contDiff_kacEval ξ K) hx' (by positivity)
      (jetTolerance_pos _).le ht ?_ hf h.le
    intro t ht
    rw [← Real.norm_eq_abs]
    exact norm_second_deriv_kacEval_le ξ K (by positivity) hξ
      (abs_le.mpr ⟨ha.trans ht.1,by linarith only [ha',ht.2]⟩)
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  rcases le_total x 0 with hh|hh
  · exact hleft (hg _ le_rfl (by norm_num) ⟨hl,by linarith⟩)
  · exact hright (hg _ (by norm_num) le_rfl ⟨hh,by linarith⟩)

end KacChapterSeven
