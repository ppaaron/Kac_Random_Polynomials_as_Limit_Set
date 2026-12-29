import KacChapterSeven.GroupSpacing

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

variable {S R U : Finset ℝ} {H X x y : ℝ}

theorem SpacingBudget.subtotal (h : SpacingBudget S X H) (hx : x ∈ S)
    (hu : U ⊆ S) (he : x ∉ U) : (∑ i ∈ U, pitchLoss X x i) ≤ H := by
  have hl : U ⊆ S.erase x := fun i hi =>
    Finset.mem_erase.mpr ⟨fun e => he (e ▸ hi),hu hi⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hl ?_).trans (h.2.2.2 x hx)
  intro y hy _
  exact pitch_nonneg (h.2.2.1 x hx) (h.2.2.1 y (Finset.mem_erase.mp hy).2)
    (Finset.mem_erase.mp hy).1.symm

theorem SpacingBudget.single (h : SpacingBudget S X H) (hx : x ∈ S)
    (hy : y ∈ S) (he : x ≠ y) : pitchLoss X x y ≤ H := by
  simpa using h.subtotal (U:={y}) hx (Finset.singleton_subset_iff.mpr hy) (by simpa using he)

theorem weight_lower {ι : Type} {U : Finset ι} {p c : ι → ℝ} (x : ℝ)
    (hc : (∑ i ∈ U, c i) ≤ H) (hl : ∀ i ∈ U, Real.exp (-c i) ≤ |lossFactor (p i) x|) :
    Real.exp (-H) ≤ |groupWeight U p x| := by
  refine (Real.exp_le_exp.mpr (neg_le_neg hc)).trans ?_
  rw [←Finset.sum_neg_distrib,Real.exp_sum,groupWeight,Finset.abs_prod]
  exact Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) hl

theorem AfterCut.nonneg {p i : ℝ} (h : AfterCut R i p) (hi : 0 ≤ i) : 0 ≤ p := by
  obtain ⟨y,_,hl,rfl,_⟩ := h
  linarith

theorem AfterCut.nearest {p i : ℝ} (h : AfterCut R i p) (hx : x ∈ R) :
    |i-p| ≤ |x-p| := by
  obtain ⟨y,_,hl,rfl,hz⟩ := h
  rw [abs_of_nonpos (by linarith : i - (i+y)/2 ≤ 0)]
  rcases le_or_gt x i with he|he
  · linarith [neg_le_abs (x-(i+y)/2)]
  linarith [hz x hx he,le_abs_self (x-(i+y)/2)]

theorem aligned_retention {p : ℝ → ℝ} (h : SpacingBudget S X H)
    (hr : R ⊆ S) (hu : U ⊆ R) (hp : ∀ i ∈ U, AfterCut R i (p i))
    (hx : x ∈ R) :
    Real.exp (-(2*H)) ≤ |groupWeight U p x| := by
  have hs := h.2.2.1
  have hv := hs x (hr hx)
  have hw (V : Finset ℝ) (hV : V ⊆ U) (he : x ∉ V) : Real.exp (-H) ≤ |groupWeight V p x| := by
    apply weight_lower x (h.subtotal (hr hx) (hV.trans (hu.trans hr)) he)
    intro i hi
    have hi' := hs i (hr (hu (hV hi)))
    exact nearest_factor hv hi' (fun e => he (e.symm ▸ hi))
      ((hp i (hV hi)).nonneg hi'.1) ((hp i (hV hi)).nearest hx)
  by_cases he : x ∈ U
  · obtain ⟨y,hy,hl,heq,_⟩ := hp x he
    have hne : |y-p x| ≤ |x-p x| := by
      rw [heq,abs_of_nonneg (by linarith : 0 ≤ y-(x+y)/2),
        abs_of_nonpos (by linarith : x-(x+y)/2 ≤ 0)]
      linarith
    have ht := nearest_factor hv (hs y (hr hy)) hl.ne ((hp x he).nonneg hv.1) hne
    have hb := (Real.exp_le_exp.mpr (neg_le_neg (h.single (hr hx) (hr hy) hl.ne))).trans ht
    rw [show -(2*H) = -H + -H by ring,Real.exp_add,groupWeight,
      ←Finset.prod_erase_mul _ _ he, abs_mul]
    exact mul_le_mul (hw _ (Finset.erase_subset x U) (Finset.notMem_erase _ _))
      hb (Real.exp_pos _).le (abs_nonneg _)
  exact (Real.exp_le_exp.mpr (by linarith [h.2.1])).trans (hw _ (Finset.Subset.refl _) he)

end KacChapterSeven
