import KacChapterSeven.LayerThreshold

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def gridRoots (m b a : Path) (σ : Bool → ℝ) (n : ℕ) (y : ℝ) (s : RowIndex)
    (w : MarkTable) := shallowLogRootCount (restoredRow m b (σ s.1) w a) n (gridTime y s)

def gridPass (n : ℕ) (c : Path) (y : ℝ) (s : RowIndex) (h : ℕ) :=
  filterAffordable (rowFilter n c (gridTime y s) h) h

theorem grid_witness {m b a c : Path} {L A B Λ κ y : ℝ} {n H C : ℕ}
    {S : Finset RowIndex} {σ : Bool → ℝ} (hσ : ∀ i, |σ i| = 1)
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hA : 0 ≤ A)
    (h : LayerThreshold m b L A B Λ κ n H) (ho : RowOffsets m b a c B n)
    (hg : RowGrid n C S y) (v : RowIndex → ℕ) (hv : ∀ s, 0 < v s)
    (hl : ∀ s ∈ S, H ≤ v s) (hu : ∀ s ∈ S, v s ≤ C)
    (he : ∀ s ∈ S, gridPass n c y s (v s)) :
    (tableLaw m).real {w | w ∉ localFailure L A n m b ∧
      ∀ s ∈ S, v s ≤ gridRoots m b a σ n y s w / 2} ≤
      Real.exp (-(Λ*∑ s ∈ S, (v s:ℝ))) := by
  let E := fun s => rowFilter n c (gridTime y s) (v s)
  let z := fun s => offsetJet m b a (σ s.1) (gridTime y s) n (v s) (E s)
  letI := table_probability (all_scales hp (by linarith))
  apply le_trans _ (h.joint C S y hg v hv hl σ hσ E he z)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro w ⟨hw,hz⟩
  apply mem_iInter₂.mpr
  intro s hs
  have hs' : (H:ℝ) ≤ v s := Nat.cast_le.mpr (hl s hs)
  have hv' := h.floor.trans hs'
  have hdepth := h.depth.trans hs'
  have hd : 16*Real.log (Real.log n) ≤ v s := by
    linarith only [hdepth,hv']
  have hr : LayerRow m b L A (σ s.1) w n (v s) :=
    ⟨hp,hL,hA,h.degree,hw,hσ _,by linarith,hd,h.price.trans hs'⟩
  have hroom : ⌈(16:ℝ)*2^s.2*v s⌉₊ ≤ n+1 := by
    apply le_trans _ (hg.room s hs)
    have := hu s hs
    gcongr
  have hz' : 2*v s ≤ gridRoots m b a σ n y s w := by have := hz s hs; omega
  exact hr.witness ho (hg.pos s) (hg.small s hs) hv' (h.slow.trans hs') (h.early.trans hs')
    hdepth (hg.dyadic s).1 (he s hs) hroom hz'

end KacChapterSeven
