import KacChapterSeven.SparsePrice

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def jointFailure (w X τ H C : ℝ) (I : Finset ℕ) :=
  spacingFailure w τ H (siteBox w X I) ∪ {z | C ≤ ((occupied (siteBox w X I) z).card:ℝ)}

variable {m b : Path} {w X τ H C L : ℝ} {u v M n k i r : ℕ} {I : Finset ℕ}

theorem joint_flag (h : I ⊆ Finset.Ico u v) : FlagWindow u v (jointFailure w X τ H C I) := by
  refine ⟨siteBox w X I,?_,fun p hp => h (Finset.mem_product.mp hp).1⟩
  intro z y he
  exact or_congr (spacingFailure_uses _ _ _ _ z y he)
    (by simp only [mem_setOf_eq,occupied_eq he])

theorem joint_numbers {a c : ℝ} (h : RateScale r) (hw : 1 ≤ w) (hx : 0 ≤ X)
    (hm : ∀ j, 2 ≤ m j) (hI : siteIntensity m w I ≤ ratePower r a)
    (hX : 1+X ≤ ratePower r c) (hc : a+c+1 ≤ H) (hu : 10001 ≤ H) (ht : H ≤ 10000000) :
    (tableLaw m).real (jointFailure w X (4*(1+X)) (ratePower r H) (ratePower r H) I)
      ≤ 2*flagPrice r := by
  have hp := siteIntensity_nn hm (zero_le_one.trans hw) I
  have hh := rate_prod hX hI hp (by linarith : c+a ≤ a+c)
  have he := h.step hc
  refine (spacing_and_number hm hw hx (by positivity) ?_ ?_).trans
    (h.twin (rate_mono _ hu) (rate_mono _ ht) (rate_mono _ hu))
  · linarith only [hh,he,rate_pos r H]
  rw [show 4*(1+X)*(1+X)=(2*(1+X))^2 by ring,Real.sqrt_sq (by positivity)]
  linarith only [hh,he,rate_pos r H]

theorem GroupScale.thin_price (g : GroupScale L n i k r) (hp : InwardParameters L m b)
    (h : RateScale r) (hx : 0 ≤ X) (hX : X ≤ ratePower r 4) :
    (tableLaw m).real (jointFailure (m i) X (4*(1+X)) (ratePower r 10040)
      (ratePower r 10040) (testLayers i r (thinDepth r))) ≤ 2*flagPrice r := by
  have hm := all_scales hp (by linarith [g.large])
  exact joint_numbers h (by linarith [hm i]) hx hm (g.thin_intensity hp h)
    (h.add (rate_zero _).symm.le hX (by norm_num : (0:ℝ)+1 ≤ 5) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)

theorem GroupScale.bottom_price (g : GroupScale L n i k r) (hp : InwardParameters L m b)
    (h : RateScale r) (hx : 0 ≤ X) (hX : X ≤ (r:ℝ)^2) :
    (tableLaw m).real (jointFailure (m i) X (4*(1+X)) (ratePower r 5000000)
      (ratePower r 5000000) (nearLayers i r)) ≤ 2*flagPrice r := by
  have hm := all_scales hp (by linarith [g.large])
  exact joint_numbers h (by linarith [hm i]) hx hm (g.full_intensity hp h)
    (h.add (rate_zero _).symm.le (hX.trans_eq (h.pow 2).symm)
      (by norm_num : (0:ℝ)+1 ≤ 20001) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)

end KacChapterSeven
