import KacChapterSeven.PeakWitness

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial

variable {S V : Finset ℝ} {l : ℝ → ℝ} {L s H Y : ℝ} {P : ℝ[X]} {p : ℕ}

/-- Testing separately after at most p−1 extra real factors diagonalizes the
selected amplitudes. No estimate of a Vandermonde determinant is needed. -/
theorem PeakWitness.diagonal (h : PeakWitness S V l L P s H (Real.exp (-H)) p)
    (hy : 0 ≤ Y) (hb : ∀ t ∈ S, t ∈ Icc 0 (2*Y)) {x : ℝ} (hx : x ∈ V)
    (hh : Real.log (1+2*Y) ≤ H) :
    Real.exp (peakLog S l L P s - (2*p+1)*H) ≤ peakTerm l L (isolatePoly P V x) s x := by
  have hv := (Finset.mem_filter.mp (h.1 hx)).2
  have ha := isolated_bound hy (fun _ ht => hb _ (h.mem ht)) h.2.2 hx (Real.exp_pos _).le
  have he : Real.exp (-2*H) ≤ Real.exp (-H)/(1+2*Y) := by
    rw [←Real.exp_log (show 0 < 1+2*Y by positivity),←Real.exp_sub,Real.exp_le_exp]
    linarith
  have hp : (↑(V.erase x).card:ℝ) ≤ p :=
    Nat.cast_le.mpr ((Finset.card_erase_le).trans_eq h.2.1)
  have hh' := (Real.log_nonneg (show 1 ≤ 1+2*Y by linarith)).trans hh
  have ht : Real.exp (-(2*p*H)) ≤ |(filterPoly (V.erase x) id).eval x| := by
    refine le_trans ?_ ((pow_le_pow_left₀ (Real.exp_pos _).le he _).trans ha)
    rw [←Real.exp_nat_mul,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hp hh']
  have hc := mul_le_mul hv ht (Real.exp_pos _).le ((Real.exp_pos _).le.trans hv)
  rw [←Real.exp_add,show peakLog S l L P s-H + -(2*p*H) =
    peakLog S l L P s-(2*p+1)*H by ring] at hc
  refine hc.trans_eq ?_
  simp only [isolatePoly,peakTerm,polyEnvelope,eval_mul,abs_mul]
  ring

theorem peakTerm_shift (l : ℝ → ℝ) (L : ℝ) (P : ℝ[X]) (s t x : ℝ) :
    peakTerm l L P s x = peakTerm l L P t x * Real.exp (L*x*(t-s)) := by
  unfold peakTerm polyEnvelope
  rw [mul_assoc (Real.exp _) _ (Real.exp _),mul_assoc |P.eval x| _ (Real.exp _),←Real.exp_add,show -(L*t*x)+L*x*(t-s) = -(L*s*x) by ring]

theorem PeakMesh.shift {r : ℕ} {Q a b t : ℝ} (h : PeakMesh S l r L Q Y a b)
    (hp : P.natDegree ≤ r) (hne : P ≠ 0) (hs : s ∈ Icc (1/3) Q) (ht : t ∈ Icc (1/3) Q) :
    peakLog S l L P s - peakLog S l L P t ≤ L*(2*Y)* |t-s| := by
  have hv := h.positive hp hne ht
  rw [sub_le_iff_le_add',peakLog,Real.log_le_iff_le_exp (h.positive hp hne hs),
    Real.exp_add,peakLog,Real.exp_log hv]
  apply markPeak_le h.ne
  intro x hx
  rw [peakTerm_shift l L P s t x]
  have hl := h.pos
  have hx' := (h.bounds x hx).1
  have hm : L*x*(t-s) ≤ L*(2*Y)* |t-s| := by
    have hx0 := hx'.1
    calc
      _ ≤ L*x* |t-s| := by gcongr; exact le_abs_self _
      _ ≤ _ := by gcongr; exact hx'.2
  exact mul_le_mul (peakTerm_le hx) (Real.exp_le_exp.mpr hm) (Real.exp_pos _).le hv.le

end KacChapterSeven
