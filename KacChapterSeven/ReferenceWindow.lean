import KacChapterSeven.LatticeWindow

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def refPoint (M : ℕ) := 1/(32*groupLength M)

def referenceSites (m : Path) (M i d : ℕ) :=
  siteWindow (m i) (i-d) (refPoint M) (2*refPoint M)

def refCount (m : Path) (M i d : ℕ) (w : MarkTable) :=
  (occupied (referenceSites m M i d) w).card

theorem refPoint_pos (M : ℕ) : 0 < refPoint M := by
  unfold refPoint groupLength
  positivity

theorem refPoint_small (M : ℕ) : 2*refPoint M ≤ 1 := by
  have hh : 1 ≤ groupLength M := Real.one_le_exp_iff.mpr (by positivity)
  rw [refPoint,←mul_div_assoc,div_le_iff₀ (by linarith)]
  linarith

theorem refPoint_test {M : ℕ} {x : ℝ} (hx : x ≤ 2*refPoint M) :
    groupLength M*x ≤ 1/8 := by
  have hh : 0 < groupLength M := Real.exp_pos _
  exact (mul_le_mul_of_nonneg_left hx hh.le).trans (by unfold refPoint; field_simp; linarith)

theorem refPoint_power (M : ℕ) : ∀ᶠ r : ℕ in atTop, 1/(r:ℝ)^1000 ≤ refPoint M := by
  have h := (tendsto_pow_atTop (α:=ℝ) (by decide : 1000 ≠ 0)).comp tendsto_natCast_atTop_atTop
  simpa only [one_div,Function.comp_def] using
    (tendsto_inv_atTop_zero.comp h).eventually (ge_mem_nhds (refPoint_pos M))

variable {m b : Path} {M n k i d r : ℕ} {L : ℝ}

theorem GroupScale.back (g : GroupScale L n i k r) (hd : d ≤ nearbyDepth r) :
    d ≤ i ∧ i-d ∈ nearLayers i r :=
  ⟨by have := g.interior.1; omega,Finset.mem_Icc.mpr ⟨Nat.sub_le_sub_left hd _,by omega⟩⟩

theorem GroupScale.back_ratio (g : GroupScale L n i k r) (hp : InwardParameters L m b)
    (hd : d ≤ nearbyDepth r) :
    m i / m (i-d) = Real.exp (4.1*d) := by
  obtain ⟨hi,hl⟩ := g.back hd
  have hm : 0 < m i := by linarith [all_scales hp (by linarith [g.large]) i]
  rw [g.index.ratio (g.near hl) hp g.large,Nat.cast_sub hi,
    show (i:ℝ)-d-i = -d by ring,mul_neg,Real.exp_neg]
  field_simp

theorem GroupScale.refMass (g : GroupScale L n i k r) (hp : InwardParameters L m b)
    (hd : d ≤ nearbyDepth r) (hc : 1/(r:ℝ)^1000 ≤ refPoint M) :
    Real.exp (4.1*((d:ℝ)-M))/64 ≤ flagMass m (referenceSites m M i d) := by
  have hm (i) : 0 < m i := by linarith [all_scales hp (by linarith [g.large]) i]
  have hr : (3:ℝ) ≤ r := by exact_mod_cast g.base
  have hw : 2 ≤ m i*(2*refPoint M-refPoint M) := by
    rw [show 2*refPoint M-refPoint M = refPoint M by ring]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (hm i).le)
    rw [←mul_div_assoc,le_div_iff₀ (by positivity),mul_one]
    refine le_trans ?_ (g.powers hp).1
    have ha := pow_le_pow_right₀ (show (1:ℝ) ≤ r by linarith)
      (show 1000+1 ≤ 10000 by decide)
    rw [pow_succ] at ha
    exact (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ r by linarith)
      (by positivity : 0 ≤ (r:ℝ)^1000)).trans (by rw [mul_comm]; exact ha)
  refine le_trans ?_ (siteWindow_mass (hm i) (refPoint_pos M).le (hm (i-d)) hw)
  rw [g.back_ratio hp hd,mul_sub,Real.exp_sub,refPoint,groupLength]
  exact le_of_eq (by ring)

end KacChapterSeven
