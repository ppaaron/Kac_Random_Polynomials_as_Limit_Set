import KacChapterSeven.SparseWindows

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def weakOrStrong (f : ℝ → ℝ) (r a : ℝ) :=
  (∀ u ∈ clockWindow a, |f u| < Real.exp (-r) ∧ |deriv f u| < Real.exp (-r)) ∨
    (∀ u ∈ clockWindow a, Real.exp r < |f u|)

theorem weak_or_strong {M : ℕ} {f : ℝ → ℝ} (hf : FewTerms f M)
    {a r : ℝ} (ha : 0 ≤ a) (hr : 2 ≤ r)
    (hv : avoidsBand f r a) (hd : avoidsBand (deriv f) r a) : weakOrStrong f r a := by
  have hr' : 0 ≤ r := by linarith
  rcases hv.split hf.differentiable.continuous hr' with hs | hs
  · left
    rcases hd.split hf.derivative.differentiable.continuous hr' with ht | ht
    · exact fun u hu => ⟨hs u hu,ht u hu⟩
    have hl := (clockWindow_bounds ha).1
    have hu : unclock a < unclock (a+1) := by linarith
    obtain ⟨u,hu',he⟩ := exists_deriv_eq_slope f hu hf.differentiable.continuous.continuousOn
      hf.differentiable.differentiableOn
    have hv' := ht u (Ioo_subset_Icc_self hu')
    rw [he,abs_div,abs_of_pos (sub_pos.mpr hu)] at hv'
    have ht' := hv'.trans_le (div_le_self (abs_nonneg _) (by linarith))
    have hh := (abs_sub _ _).trans_lt (add_lt_add (hs _ (right_mem_Icc.mpr hu.le))
      (hs _ (left_mem_Icc.mpr hu.le)))
    linarith only [Real.exp_le_one_iff.mpr (show -r ≤ 0 by linarith),
      Real.add_one_le_exp r,hr,ht',hh]
  exact Or.inr hs

theorem FewTerms.dichotomy {M : ℕ} {f : ℝ → ℝ} (hf : FewTerms f M)
    {a r : ℝ} (ha : 1 ≤ a) (hr : 2 ≤ r) (N : ℕ) :
    ∃ J : Finset ℕ, (J.card:ℝ) ≤ 6000*M^3*(1+r) ∧ ∀ j < N, j ∉ J → weakOrStrong f r (a+j) := by
  have hr' : 0 ≤ r := by linarith
  obtain ⟨S,hs,hS⟩ := hf.band_cover ha hr' N
  obtain ⟨U,hu,hU⟩ := hf.derivative.band_cover ha hr' N
  refine ⟨S ∪ U,?_,fun j hj hn =>
    weak_or_strong hf (by linarith) hr (hS j hj (fun ht => hn (Finset.mem_union_left _ ht)))
      (hU j hj (fun ht => hn (Finset.mem_union_right _ ht)))⟩
  have h₁ : ((S ∪ U).card:ℝ) ≤ S.card+U.card := by exact_mod_cast Finset.card_union_le S U
  push_cast at hu
  linarith only [hs,hu,h₁,show 0 ≤ (M:ℝ)^3*(1+r) by positivity]

end KacChapterSeven
