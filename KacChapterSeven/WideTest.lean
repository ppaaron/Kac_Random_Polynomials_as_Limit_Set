import KacChapterSeven.WideMesh

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

variable {M n i k r : ℕ} {m b : Path} {L Y : ℝ} {z : MarkTable} {f : ℝ → MarkIndex}

theorem TopSite.large_test (g : GroupScale L n i k r) (hp : InwardParameters L m b)
    (h : WindowSize M r) (hl : L ≤ ratePower r 10100) (hy : Y = windowWidth M r L)
    (ht : TopSite (m i) (visibleSites (m i) (2*Y) r (nearLayers i r) z) f)
    (hb : z ∉ wideBad m i r Y) :
    LargeTest (siteList (m i) (2*Y) r (nearLayers i r) z) (siteLabel i f) M r
      (rateSteps M r) (rateCeil r 400) (rateCeil r 1700) (rateCeil r 2200) L
      (3*groupLength M) Y (-(gridDepth r:ℝ)) (nearbyDepth r) (ratePower r (-200))
      (1000*Real.log r) (ratePower r 8500) (ratePower r 9750) := by
  have hh := ht.wide g hp h hl hy hb
  subst Y
  have hu := (h.width g.large).2
  have hv := hh.width.le
  refine ⟨h.grid_scale.1,hh,h.packing ?_,h.degree_cost,h.peak_cost hv hu,
    h.descent hh.pos hl,neg_nonpos.mpr (Nat.cast_nonneg _) |>.trans (Nat.cast_nonneg _),(h.peak_loss hv hu).1.trans
      (rate_mono _ (by norm_num)),⟨by linarith [h.level],(rate_pos _ _).le⟩,
    h.wide_budget g.large hl⟩
  have hw : 0 < m i := by linarith [all_scales hp (by linarith [g.large]) i]
  exact separated_of_spacing (S:=siteBox (m i) (2*windowWidth M r L) (nearLayers i r))
    (z:=z) hw (fun h => hb (Or.inr (Or.inl h)))
    (Finset.image_mono _ (visible_box hw (by positivity)))

theorem GroupScale.within (g : GroupScale L n i k r) (hp : InwardParameters L m b)
    {p : MarkIndex} (hx : sitePosition (m i) p ≤ (r:ℝ)^2) :
    p.2 ≤ n ∧ (p.2:ℝ) ≤ m i*Real.exp (gapTrim n) := by
  have hw : 0 < m i := by linarith [all_scales hp (by linarith [g.large]) i]
  have hs : (p.2:ℝ) ≤ m i*r^2 := by rw [mul_comm]; exact (div_le_iff₀ hw).mp hx
  have hr : (3:ℝ) ≤ r := by exact_mod_cast g.base
  have hg : (r:ℝ)^2 ≤ Real.exp (gapTrim n) := by
    rw [←Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_pow,
      Real.log_exp,Nat.cast_ofNat]
    linarith only [g.trim,g.log_base]
  exact ⟨Nat.cast_le (α:=ℝ) |>.mp (hs.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ r) (by decide : 2 ≤ 10000)) hw.le).trans
    (g.powers hp).2)),hs.trans (mul_le_mul_of_nonneg_left hg hw.le)⟩

end KacChapterSeven
