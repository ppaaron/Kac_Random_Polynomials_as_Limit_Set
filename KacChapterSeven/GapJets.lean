import KacChapterSeven.RightCut

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def gapResidual (m b : Path) (L H : ℝ) (n k : ℕ) (s : Bool) (w : MarkTable) :=
  kacSechEval (signedFull m b k s w) (gapDegree L H n k) -
  kacSechEval (signedPrefix m b k s w) (gapDegree L H n k)

def gapJetCost (L H : ℝ) (P n k : ℕ) (u : ℝ) :=
  10 * Real.exp (-u) * (Real.log n)^2 + ((n:ℝ)⁻¹ + segmentError L H P n k u) + (n:ℝ)⁻¹

theorem gap_jet {L H : ℝ} {P n k j : ℕ} {z : GapWorld} {m b : Path}
    (hL : 30 ≤ L) (hm : ∀ i, 2 ≤ m i) (hn : 11 ≤ n) (hH : 2 ≤ H)
    (hd : 20*Real.log n + 2 ≤ Real.exp (H/2))
    (hk : k < gapHorizon L n) (hkn : k < n) (hj : j < gapCells L k)
    (s : Bool) (hz : RegularGaps z) (ht : z ∉ gapNormFails L n)
    (hc : cleanSplice m b L H P n z)
    (hx : ∀ i ≤ n, |byDegree b (gapSplice L H n z) i| ≤ (n:ℝ)^10)
    (hg : ∀ i : ℕ, |rawGap (k,s) z i| ≤ (n:ℝ)^10*((i:ℝ)+1))
    {u : ℝ} (hu : gapInterior L H n k u) (hv : u ∈ clockWindow (cellStart L k j)) :
    JetClose (clockProcess (gapRef (k,s) z) + gapResidual m b L H n k s (gapSplice L H n z))
      (kacSechEval (signedFull m b k s (gapSplice L H n z)) n) u (gapJetCost L H P n k u) := by
  have hh : 0 < H := by linarith
  have ha : 0 ≤ cellStart L k j := by
    have := gapStart_pos hL k
    unfold cellStart
    positivity
  have hd' := gapDegree_succ hL hh.le hu.live
  have hdn := (Nat.le_succ (gapDegree L H n k)).trans
    (hd'.trans_le (rightCut_le (by omega) hh.le k))
  obtain ⟨h₁,h₂,h₃⟩ := hu.depth hL hh.le hd
  have h0 : 1 ≤ u := by linarith [gapStart_pos hL k,hu.1]
  have hw := gap_parity s hz ht hk hj h0 (clockWindow_image ha hv)
  have he := segment_jet hL hh hkn hu.live hc s hd' h₁
  have hgf := gap_series_tail hn hdn h₁ h₂ h₃ hg
  rw [←(hz (k,s)).2.1] at hgf
  have hxf := gap_series_tail hn hdn h₁ h₂ h₃ (signedFull_bound hm hx k s)
  rw [finitePath_series,finitePath_agree _ hdn] at hxf
  exact differential_shift (clockProcess_deriv _ _).differentiableAt
    (differentiable_kacSechEval _ _ u) (differentiable_kacSechEval _ _ u)
    (hw.trans (hgf.trans he.symm)) hxf.symm

end KacChapterSeven
