import KacChapterSeven.LayerPartition

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial KacLimitSet2611

variable {m b : Path} {L w A Y s H D : ℝ} {n T p t : ℕ} {i : ℝ → ℕ × ℕ}
    {l : ℝ → ℝ} {S V : Finset ℝ} {E : Set GapWorld} {P : ℝ[X]}

theorem PrefixPicks.layer_event (h : PrefixPicks m b L n T w A l V i E)
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hh : 0 < gapTrim n) (hA : 0 < A)
    (hy : 0 ≤ Y) (hb : ∀ x ∈ S, x ∈ Icc 0 (2*Y))
    (hv : PeakWitness S V l L P s H (Real.exp (-H)) p) (hl : Real.log (1+2*Y) ≤ H)
    (hd : (2*p+1)*H + 4 ≤ D/2) {σ : ℝ} (hσ : |σ| = 1)
    (R : Measure GapArray) [IsProbabilityMeasure R] (he : MeasurableSet E)
    (hf : AfterStable t E) (ht : ∀ y ∈ V, t ≤ (i y).1) :
    LayerEvent ((R.prod (tableLaw m)).restrict E) t T
      (prefixEvent b L n T σ w s (prefixThreshold S l L A D P s) V P)
      (Real.exp (-(p*D/2))) := by
  have hg := prefixEvent_meas b L n T σ w s (prefixThreshold S l L A D P s) V P
  refine ⟨hg,(Real.exp_pos _).le,fun _ hj => prefixEvent_later _ _ _ _ _ _ _ _ _ _ hj,?_⟩
  intro C hc hs
  have hh' : PrefixPicks m b L n T w A l V i (C ∩ E) :=
    { h with present := fun y hy z hz => h.present y hy z hz.2 }
  have hu := hh'.probability hp hL hh hA hy hb hv hl hd hσ R (hc.inter he)
    (fun y hy => (hs.inter hf) _ (ht y hy))
  rw [measureReal_restrict_apply (hc.inter hg),measureReal_restrict_apply hc,
    inter_right_comm]
  exact hu

def testSweep (b : Path) (L : ℝ) (n T : ℕ) (w A D : ℝ) (C S : Finset ℝ) (l : ℝ → ℝ)
    (V : ℝ → Finset ℝ) (P : ℝ[X]) :=
  ⋃ s ∈ C, ⋃ σ ∈ ({1,-1} : Finset ℝ), prefixEvent b L n T σ w s
    (prefixThreshold S l L A D P s) (V s) P

theorem test_sweep_bound {C : Finset ℝ} {U : ℝ → Finset ℝ} {idx : ℝ → ℝ → ℕ × ℕ}
    (h : ∀ s ∈ C, PrefixPicks m b L n T w A l (U s) (idx s) E)
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hh : 0 < gapTrim n) (hA : 0 < A)
    (hy : 0 ≤ Y) (hb : ∀ x ∈ S, x ∈ Icc 0 (2*Y))
    (hv : ∀ s ∈ C, PeakWitness S (U s) l L P s H (Real.exp (-H)) p)
    (hl : Real.log (1+2*Y) ≤ H)
    (hd : (2*p+1)*H + 4 ≤ D/2)
    (R : Measure GapArray) [IsProbabilityMeasure R] (he : MeasurableSet E)
    (hf : AfterStable t E) (ht : ∀ s ∈ C, ∀ y ∈ U s, t ≤ (idx s y).1) :
    LayerEvent ((R.prod (tableLaw m)).restrict E) t T (testSweep b L n T w A D C S l U P)
      (C.card*(2*Real.exp (-(p*D/2)))) := by
  apply LayerEvent.biUnion _ _ (by positivity)
  intro s hs
  have hn : (({1,-1} : Finset ℝ).card:ℝ) = 2 := by norm_num
  nth_rw 1 [←hn]
  apply LayerEvent.biUnion _ _ (by positivity)
  intro σ hσ
  have hσ' : |σ| = 1 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hσ
    rcases hσ with rfl|rfl <;> norm_num
  exact (h s hs).layer_event hp hL hh hA hy hb (hv s hs) hl hd hσ' R he hf (ht s hs)

end KacChapterSeven
