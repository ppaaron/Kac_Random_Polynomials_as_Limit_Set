import KacChapterSeven.GroupScale

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

variable {L : ℝ} {n i k r l : ℕ} {m b : Path}

def nearLayers (i r : ℕ) := Finset.Icc (i-nearbyDepth r) (i+nearbyDepth r)

theorem GroupScale.interior (g : GroupScale L n i k r) :
    firstLayer k + nearbyDepth r ≤ i ∧ i + nearbyDepth r ≤ firstLayer k+k := by
  obtain ⟨hl,hr⟩ := g.index
  have ha := g.time
  have hb := g.ends.trans (min_le_left _ _)
  unfold topTime at ha hb
  unfold gapStart width at hb
  have hv : (nearbyDepth r:ℝ) ≤ (i-firstLayer k:ℕ) := by linarith [g.depth,g.hh]
  have hw : (↑(i-firstLayer k:ℕ):ℝ)+nearbyDepth r ≤ k := by linarith [g.depth,g.hh]
  have ht : nearbyDepth r ≤ i-firstLayer k := Nat.cast_le.mp hv
  have ht' : i-firstLayer k + nearbyDepth r ≤ k := by exact_mod_cast hw
  omega

theorem GroupScale.near (g : GroupScale L n i k r) (hl : l ∈ nearLayers i r) :
    ordinaryIndex k l := by
  obtain ⟨ha,hb⟩ := g.interior
  obtain ⟨hc,hd⟩ := Finset.mem_Icc.mp hl
  exact ⟨by omega,by omega⟩

theorem GroupScale.scales (g : GroupScale L n i k r) (hp : InwardParameters L m b) :
    Real.exp (4*gapTrim n) ≤ m i ∧ m i*Real.exp (4*gapTrim n) ≤ n := by
  have hm : 0 < m i := by linarith [all_scales hp (by linarith [g.large]) i]
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := g.degree; omega)
  have ht : 0 ≤ clusterTime L k := by
    have := g.large
    unfold clusterTime
    have hl : 0 < L := by linarith
    positivity
  rw [←Real.le_log_iff_exp_le hm,←Real.log_le_log_iff (by positivity) hn,
    Real.log_mul hm.ne' (Real.exp_ne_zero _),Real.log_exp,g.index.time hp]
  exact ⟨by linarith [g.time],g.ends.trans (min_le_right _ _)⟩

theorem GroupScale.powers (g : GroupScale L n i k r) (hp : InwardParameters L m b) :
    (r:ℝ)^10000 ≤ m i ∧ m i*(r:ℝ)^10000 ≤ n := by
  have hv : (0:ℝ) < r := by exact_mod_cast (show 0 < r by have := g.base; omega)
  have ht : (r:ℝ)^10000 ≤ Real.exp (4*gapTrim n) := by
    rw [←Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_pow,Real.log_exp]
    push_cast
    linarith only [g.trim,g.log_base]
  exact ⟨ht.trans (g.scales hp).1,(mul_le_mul_of_nonneg_left ht (by
    linarith [all_scales hp (by linarith [g.large]) i])).trans (g.scales hp).2⟩

theorem ordinaryIndex.ratio (hi : ordinaryIndex k i) (hl : ordinaryIndex k l)
    (hp : InwardParameters L m b) (hL : 30 ≤ L) :
    m l = m i*Real.exp (4.1*((l:ℝ)-i)) := by
  have hm := all_scales hp (by linarith)
  have hn : 0 < m l := by linarith [hm l]
  have hr : 0 < m i := by linarith [hm i]
  apply Real.log_injOn_pos hn (show 0 < m i*Real.exp (4.1*((l:ℝ)-i)) by positivity)
  rw [Real.log_mul hr.ne' (Real.exp_ne_zero _),Real.log_exp,hi.time hp,hl.time hp]
  unfold topTime
  rw [Nat.cast_sub hi.1,Nat.cast_sub hl.1]
  ring

end KacChapterSeven
