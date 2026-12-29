import KacChapterSeven.WeightedDecay

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial

def weightedMax (P : ℝ[X]) (L s : ℝ) :=
  sSup (polyEnvelope P L s '' Ici 0)

theorem weighted_maximum {r : ℕ} {P : ℝ[X]} (hp : P.natDegree ≤ r) (hne : P ≠ 0)
    {L s Y : ℝ} (hL : 0 < L) (hs : 1/3 ≤ s) (hy : 0 < Y) (hc : (s+24)*r ≤ L*Y/12) :
    0 < weightedMax P L s ∧
    (∃ x ∈ Icc (0:ℝ) Y, polyEnvelope P L s x = weightedMax P L s) ∧
    (∀ x, 0 ≤ x → polyEnvelope P L s x ≤ weightedMax P L s) ∧
    ∀ x, Y ≤ x → polyEnvelope P L s x ≤ weightedMax P L s * Real.exp (-(L*x/6)) := by
  have hf : Continuous (polyEnvelope P L s) :=
    P.continuous.abs.mul (by fun_prop)
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hy.le) hf.continuousOn
  obtain ⟨y,hy',hne'⟩ := (Ioo_infinite hy).exists_notMem_finite (finite_setOf_isRoot hne)
  have hyz : P.eval y ≠ 0 := hne'
  have hpos : 0 < polyEnvelope P L s x :=
    lt_of_lt_of_le (mul_pos (abs_pos.mpr hyz) (Real.exp_pos _))
      (hmax (Ioo_subset_Icc_self hy'))
  have hle : (r:ℝ)/L ≤ Y := by
    apply (div_le_iff₀ hL).mpr
    nlinarith [mul_nonneg (show 0 ≤ s by linarith) (Nat.cast_nonneg (α:=ℝ) r)]
  have ht (u : ℝ) (hu : Y ≤ u) :
      polyEnvelope P L s u ≤ polyEnvelope P L s x * Real.exp (-(L*u/6)) :=
    weighted_decay hp hL hs hpos.le (fun t ht => hmax ⟨ht.1,ht.2.trans hle⟩)
      (hc.trans (by linarith [mul_le_mul_of_nonneg_left hu hL.le]))
  have ha (u : ℝ) (hu : 0 ≤ u) : polyEnvelope P L s u ≤ polyEnvelope P L s x := by
    rcases le_total u Y with h|h
    · exact hmax ⟨hu,h⟩
    exact (ht u h).trans (mul_le_of_le_one_right hpos.le
      (Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity))))
  have he : weightedMax P L s = polyEnvelope P L s x :=
    IsGreatest.csSup_eq ⟨⟨x,hx.1,rfl⟩,by rintro _ ⟨u,hu,rfl⟩; exact ha u hu⟩
  rw [he]
  exact ⟨hpos,⟨x,hx,rfl⟩,ha,ht⟩

end KacChapterSeven
