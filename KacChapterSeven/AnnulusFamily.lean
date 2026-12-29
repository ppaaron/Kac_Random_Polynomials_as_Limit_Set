import KacChapterSeven.ShortSetTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def inAnnulusRange (n k : ℕ) (ρ : ℝ) :=
  16 ≤ (2:ℝ)^k ∧ 2*Real.log (Real.log n) ≤ (2:ℝ)^k ∧
    ⌈16*(2:ℝ)^k*(gridCap ρ n:ℝ)⌉₊ ≤ n+1

open scoped Classical in
def annulusFamily (n : ℕ) (ρ : ℝ) :=
  ((Finset.univ : Finset Bool) ×ˢ Finset.range (rowDepth n)).filter
    fun s => inAnnulusRange n s.2 ρ

theorem gridCap_pos {ρ : ℝ} (hr : 0 < ρ) {n : ℕ} (hn : 3 ≤ n) :
    0 < gridCap ρ n :=
  Nat.ceil_pos.mpr (div_pos (mul_pos hr (zero_lt_one.trans_le (row_depth hn).1)) (by norm_num))

theorem mem_annulusFamily {ρ : ℝ} (hr : 0 < ρ) {n : ℕ} (hn : 3 ≤ n) (s : RowIndex) :
    s ∈ annulusFamily n ρ ↔ inAnnulusRange n s.2 ρ := by
  classical
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  refine Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr ?_⟩
  have hh : (2:ℝ)^s.2 ≤ (n:ℝ)+1 := by
    have hc : (1:ℝ) ≤ gridCap ρ n := by exact_mod_cast gridCap_pos hr hn
    have h' := Nat.ceil_le.mp h.2.2
    push_cast at h'
    linarith only [h',mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (2:ℝ)^s.2),
      show 0 ≤ (2:ℝ)^s.2 by positivity]
  by_contra! he
  have ht := (row_depth hn).2.1.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) he)
  exact hh.not_gt (by exact_mod_cast ht)

theorem annulus_card {n : ℕ} (hn : 3 ≤ n) (ρ : ℝ) :
    ((annulusFamily n ρ).card:ℝ) ≤ 10*Real.log n := by
  classical
  have hc := Finset.card_filter_le
    ((Finset.univ : Finset Bool) ×ˢ Finset.range (rowDepth n)) (fun s => inAnnulusRange n s.2 ρ)
  have h : (annulusFamily n ρ).card ≤ 2*rowDepth n := by
    simpa only [Finset.card_product,Finset.card_range,Finset.card_univ,Fintype.card_bool]
      using hc
  have h' : ((annulusFamily n ρ).card:ℝ) ≤ 2*rowDepth n := by exact_mod_cast h
  linarith only [h',(row_depth hn).2.2]

theorem annulus_grid {n : ℕ} (hn : 3 ≤ n) {ρ : ℝ} (hr : 0 < ρ) (j : Fin 1024) :
    RowGrid n (gridCap (ρ/1024) n) (annulusFamily n ρ) (shallowMicrocellFactor j) := by
  obtain ⟨hl,hu⟩ := shallowMicrocellFactor_bounds j
  have h (s : RowIndex) (hs : s ∈ annulusFamily n ρ) := (mem_annulusFamily hr hn s).mp hs
  refine ⟨hl,hu,?_,?_,?_⟩
  · intro s hs
    rw [gridTime,div_le_iff₀ (by positivity)]
    linarith only [hu,(h s hs).1]
  · intro s hs
    rw [gridTime,inv_div,le_div_iff₀ (by linarith)]
    linarith only [(h s hs).2.1,mul_le_mul_of_nonneg_left hu
      (Real.log_nonneg (row_depth hn).1)]
  · intro s hs
    apply le_trans _ (h s hs).2.2
    unfold gridCap
    have := (row_depth hn).1
    gcongr
    linarith

end KacChapterSeven
