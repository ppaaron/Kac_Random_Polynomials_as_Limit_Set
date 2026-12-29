import KacChapterSeven.WindowCover

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem FewTerms.band_cover {M : ℕ} {f : ℝ → ℝ} (hf : FewTerms f M)
    {a r : ℝ} (ha : 1 ≤ a) (hr : 0 ≤ r) (N : ℕ) :
    ∃ J : Finset ℕ, (J.card:ℝ) ≤ 655*M^3*(1+r) ∧ ∀ j < N, j ∉ J → avoidsBand f r (a+j) := by
  obtain ⟨d,hd,c,p,rfl⟩ := hf
  by_cases hh : d = 0
  · subst d
    refine ⟨∅,by simp; positivity,?_⟩
    intro j _ _ u _ h
    have h₁ := h.1
    simp at h₁
    exact (Real.exp_pos _).not_ge h₁
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  obtain ⟨S,hs,he,hw⟩ := sparse_transition_interval_cover (Nat.pos_of_ne_zero hh) c p hr
  rw [few_terms_profile]
  have hv := window_cover (f:=sparseTanhProfile c p) (r:=r) ha N (S:=S)
    (fun u hu hl hu' => (he u).mp ⟨hu,hl,hu'⟩)
    (fun i hi => ⟨(hw i hi).2.1,(hw i hi).2.2.1⟩)
  obtain ⟨J,hJ,hj⟩ := hv
  refine ⟨J,hJ.trans ?_,hj⟩
  have h1 : (S.card:ℝ) ≤ 5*d^2 := by
    have h₁ : (S.card:ℝ) ≤ 4*d^2+1 := by exact_mod_cast hs
    nlinarith
  have h2 : 128*(d:ℝ)*(1+r)+3 ≤ 131*d*(1+r) := by nlinarith
  refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans ?_
  rw [show 5*(d:ℝ)^2*(131*d*(1+r)) = 655*d^3*(1+r) by ring]
  gcongr

theorem avoidsBand.split {f : ℝ → ℝ} {a r : ℝ} (h : avoidsBand f r a)
    (hf : Continuous f) (hr : 0 ≤ r) :
    (∀ u ∈ clockWindow a, |f u| < Real.exp (-r)) ∨ ∀ u ∈ clockWindow a, Real.exp r < |f u| := by
  by_cases hs : ∀ u ∈ clockWindow a, |f u| < Real.exp (-r)
  · exact Or.inl hs
  right
  push Not at hs
  obtain ⟨u,hu,h₁⟩ := hs
  intro v hv
  by_contra! h₂
  have hv' : |f v| < Real.exp (-r) := lt_of_not_ge (fun he => h v hv ⟨he,h₂⟩)
  obtain ⟨w,hw,hf'⟩ := intermediate_value_uIcc (a:=v) (b:=u) hf.abs.continuousOn
    (mem_uIcc_of_le hv'.le h₁)
  have hw' : w ∈ clockWindow a := (uIcc_subset_Icc hv hu) hw
  apply h w hw'
  change |f w| = Real.exp (-r) at hf'
  rw [hf']
  exact ⟨le_rfl,Real.exp_le_exp.mpr (by linarith)⟩

end KacChapterSeven
