import KacChapterSeven.LayerWitness
import KacFiniteMomentLimitSet.ThresholdBadMass
import KacFiniteMomentLimitSet.MicrocellFilterLoss

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def gridTime (y : ℝ) (s : RowIndex) := y/(2:ℝ)^s.2

structure RowGrid (n C : ℕ) (S : Finset RowIndex) (y : ℝ) : Prop where
  lo : 1 ≤ y
  hi : y ≤ 2
  small : ∀ s ∈ S, gridTime y s ≤ 1/8
  scale : ∀ s ∈ S, Real.log (Real.log n) ≤ (gridTime y s)⁻¹
  room : ∀ s ∈ S, ⌈(16:ℝ)*2^s.2*C⌉₊ ≤ n+1

theorem RowGrid.dyadic {n C : ℕ} {S : Finset RowIndex} {y : ℝ}
    (hg : RowGrid n C S y) (s : RowIndex) :
    1 ≤ gridTime y s * 2^s.2 ∧ gridTime y s * 2^s.2 ≤ 2 := by
  rw [gridTime,div_mul_cancel₀ _ (by positivity)]
  exact ⟨hg.lo,hg.hi⟩

theorem RowGrid.pos {n C : ℕ} {S : Finset RowIndex} {y : ℝ}
    (hg : RowGrid n C S y) (s : RowIndex) : 0 < gridTime y s :=
  div_pos (zero_lt_one.trans_le hg.lo) (by positivity)

def LayerJoint (m b : Path) (Λ : ℝ) (n H : ℕ) :=
  ∀ (C : ℕ) (S : Finset RowIndex) (y : ℝ), RowGrid n C S y →
    ∀ (h : RowIndex → ℕ), (∀ s, 0 < h s) → (∀ s ∈ S, H ≤ h s) →
    ∀ (σ : Bool → ℝ), (∀ i, |σ i| = 1) → ∀ E : RowIndex → Finset ℕ,
    (∀ s ∈ S, filterAffordable (E s) (h s)) →
    ∀ z : ∀ s, Fin ⌊jetFraction*h s⌋₊ → ℝ,
    (tableLaw m).real (⋂ s ∈ S, layerJetEvent m b (fun i => (σ s.1)^i) jetFraction
      (1/256) (gridTime y s) (h s) (E s) (jetPrefix s.2 (h s)) (z s)) ≤
      Real.exp (-(Λ*∑ s ∈ S, (h s:ℝ)))

theorem layer_joint {m b : Path} {L Λ : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hΛ : 0 < Λ) :
    ∃ δ > 0, ∃ H₀ ≥ 1, ∀ n H : ℕ, 3 ≤ Real.log n → 1/(Real.log n)^6+2/Real.log (Real.log n) ≤ δ →
      H₀ ≤ (H:ℝ) → 2*jetFloor L (1/256) (Real.log n) ≤ H → LayerJoint m b Λ n H := by
  obtain ⟨δ,hδ,H₀,hH,hj⟩ := layer_joint_rate hp hL
    (by norm_num [jetFraction] : 0 < jetFraction) (by norm_num : (0:ℝ)<1/256) hΛ
    (by norm_num [jetFraction,removalFraction] : removalFraction ≤ jetFraction/16)
    (by norm_num [jetFraction]) layer_jet_base layer_jet_exponent
  refine ⟨δ,hδ,H₀,hH,?_⟩
  intro n H hn ht h₀ hf C S y hg h hh hmin σ hσ E he z
  exact hj _ hn ht S (fun s => (h s:ℝ)) (gridTime y) (fun i j => σ i ^ j) E
    (fun s => Nat.cast_pos.mpr (hh s)) (fun i j => by rw [abs_pow,hσ,one_pow])
    (fun s hs => ⟨hg.pos _,hg.small s hs,hg.scale s hs⟩) (fun s _ => hg.dyadic s)
    (fun s hs => ⟨h₀.trans (Nat.cast_le.mpr (hmin s hs)),hf.trans (Nat.cast_le.mpr (hmin s hs))⟩)
    he z

end KacChapterSeven
