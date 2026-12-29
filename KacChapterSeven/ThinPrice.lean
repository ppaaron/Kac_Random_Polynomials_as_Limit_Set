import KacChapterSeven.RatePrice

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

variable {M n i k r : ℕ} {L : ℝ} {m b : Path}

def thinFailure (m : Path) (M i r : ℕ) :=
  {w : MarkTable | refCount m M i (thinDepth r) w ≤ 2*r}

theorem thin_flag (h : RateScale r) :
    FlagWindow (i-nearbyDepth r) (i+nearbyDepth r+1) (thinFailure m M i r) := by
  refine ⟨referenceSites m M i (thinDepth r),?_,?_⟩
  · intro x y he
    simp only [thinFailure,mem_setOf_eq,refCount,occupied_eq he]
  intro p hp
  rw [Finset.mem_Ico,(layerSites_mem.mp hp).1]
  have := h.thin
  omega

theorem thin_price (g : GroupScale L n i k r) (hp : InwardParameters L m b)
    (h : WindowSize M r) : (tableLaw m).real (thinFailure m M i r) ≤ flagPrice r := by
  let S := referenceSites m M i (thinDepth r)
  have he : ratePower r 10001 ≤ flagMass m S := by
    refine le_trans ?_ (g.refMass hp h.thin h.reference)
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 64)]
    refine (mul_le_mul_of_nonneg_left (show 64 ≤ Real.exp 64 by
      linarith only [Real.add_one_le_exp 64]) (rate_pos _ _).le).trans ?_
    rw [ratePower,←Real.exp_add,Real.exp_le_exp]
    have hh := h.height
    unfold groupLength at hh
    unfold thinDepth
    linarith only [hh,Real.add_one_le_exp (4.1*M),Nat.cast_nonneg (α:=ℝ) M,
      Nat.le_ceil (10010/41000*Real.log r)]
  have hs : 4*(2*(r:ℝ)) ≤ flagMass m S := by
    have hv := h.step (by norm_num : (10000:ℝ)+1 ≤ 10001)
    rw [h.eq] at hv
    linarith only [hv,he,h.r_ge]
  have ha : thinFailure m M i r = {w | ((occupied S w).card:ℝ) ≤ 2*r} := by
    ext w
    simp only [thinFailure,refCount,mem_setOf_eq,S]
    norm_cast
  rw [ha]
  exact (occupied_lower (all_scales hp (by linarith [g.large])) S hs).trans (h.pay he)

theorem RateScale.cells {X a b c : ℝ} (h : RateScale r) (hx : 0 ≤ X)
    (hu : X ≤ ratePower r a) (hc : a-b+1 ≤ c) (hc' : 1 ≤ c) :
    ((sparseCells X (ratePower r b)).card:ℝ) ≤ ratePower r c := by
  have hb := rate_pos r b
  rw [sparseCells,Finset.card_range,Nat.cast_add,Nat.cast_one]
  have hs := (Nat.floor_le (div_nonneg hx hb.le)).trans
    (div_le_div_of_nonneg_right hu hb.le)
  rw [rate_div] at hs
  exact h.add hs (rate_zero _).symm.le hc (by simpa)

end KacChapterSeven
