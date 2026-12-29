import KacChapterSeven.TailPenalty

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 Polynomial

def siteEval (w L s : ℝ) (P : ℝ[X]) (b : Path) (σ : ℝ) (v : MarkTable) (p : MarkIndex) :=
  signedTerm b σ v p * kernelVal P L s (sitePosition w p)

def errorScale (A W J : ℝ) := A*W*Real.exp (-J)

theorem errorScale_nn {A W : ℝ} (ha : 0 ≤ A) (hw : 0 ≤ W) (J : ℝ) :
    0 ≤ errorScale A W J := by unfold errorScale; positivity

theorem site_eval_bound {w L s σ A W U V B J : ℝ} {P : ℝ[X]} {b : Path} {p : MarkIndex}
    {v : MarkTable} (hv : validMarks (byLayer v)) (hσ : |σ| = 1)
    (ha : 0 ≤ A) (hw : 0 ≤ W) (hb : |b p.1| ≤ A*Real.exp U)
    (hk : polyEnvelope P L s (sitePosition w p) ≤ W*Real.exp V)
    (hc : U+2+V ≤ -J-B) :
    |siteEval w L s P b σ v p| ≤ errorScale A W J * Real.exp (-B) := by
  have hf := ((site_term b hv hσ p).2.trans
    (mul_le_mul (by linarith only [Real.add_one_le_exp 2] : 2 ≤ Real.exp 2) hb
      (abs_nonneg _) (Real.exp_pos _).le))
  rw [siteEval,abs_mul,kernel_abs]
  refine (mul_le_mul hf hk (by unfold polyEnvelope; positivity) (by positivity)).trans ?_
  rw [show Real.exp 2*(A*Real.exp U)*(W*Real.exp V) =
    A*W*Real.exp (U+2+V) by rw [Real.exp_add,Real.exp_add]; ring,
    errorScale,mul_assoc _ (Real.exp (-J)),←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hc])) (by positivity)

variable {P : ℝ[X]} {s W J R σ : ℝ} {d e : ℕ} {p : MarkIndex}
variable {m b : Path} {L : ℝ} {M n k i r₀ r l : ℕ} {z : GapWorld}
  (h : ErrorSetup m b L M n k i r₀ r)

include h

theorem ErrorSetup.lower_term (a : LayerPolicy M r d e L J)
    (hk : KernelBound P L s W (windowWidth M r L) r e) (hz : GroupSample m b L n z)
    (hs : |σ| = 1) (ha : firstLayer k ≤ p.1) (hl : p.1 < i-d) :
    |siteEval (m i) L s P b σ (sampledTable L n z) p| ≤ errorScale |b i| W (J+0) *
      Real.exp (-sitePenalty m i r (windowWidth M r L) p) := by
  have he : p.1+d+1 ≤ i := by omega
  have hd := Nat.cast_le (α:=ℝ) |>.mpr he
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_add] at hd
  have hv := a.lower ((i:ℝ)-p.1) (by linarith only [hd])
  refine site_eval_bound hz.spliced hs (abs_nonneg _) hk.nn (h.below ha (by omega)).le
    (hk.tilt h.scale.large (zero_le_one.trans h.width.1) (position_nn (h.positive i) p)) ?_
  rw [sitePenalty,shortCoord,h.gap_before ha (by omega)]
  linarith only [hv,hd,Nat.cast_nonneg (α:=ℝ) d]

theorem ErrorSetup.tail_term
    (hk : KernelBound P L s W (windowWidth M r L) r e) (hz : GroupSample m b L n z)
    (hs : |σ| = 1) (ha : firstLayer k ≤ p.1)
    (hx : windowWidth M r L ≤ sitePosition (m i) p ∨ e < nearbyDepth r)
    (hc : 2*L*layerGap m i p.1+2 + (-(L*sitePosition (m i) p/6)) ≤
      -(J+R)-sitePenalty m i r (windowWidth M r L) p) :
    |siteEval (m i) L s P b σ (sampledTable L n z) p| ≤ errorScale |b i| W (J+R) *
      Real.exp (-sitePenalty m i r (windowWidth M r L) p) :=
  site_eval_bound hz.spliced hs (abs_nonneg _) hk.nn (h.height ha)
    (hk.tail _ (position_nn (h.positive i) p) hx) hc

end KacChapterSeven
