import KacChapterSeven.ResidualDerivative

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem integer_grid_card {S : Finset ℕ} {a b c : ℝ} (hab : a ≤ b)
    (h : ∀ j ∈ S, c + j ∈ Icc a b) : (S.card:ℝ) ≤ b-a+1 := by
  by_cases hs : S.Nonempty
  · let p := S.min' hs
    let q := S.max' hs
    have hp := h p (S.min'_mem hs)
    have hq := h q (S.max'_mem hs)
    have hl : p ≤ q := S.min'_le q (S.max'_mem hs)
    have hu : S ⊆ Finset.Icc p q := fun j hj =>
      Finset.mem_Icc.mpr ⟨S.min'_le j hj,S.le_max' j hj⟩
    have ht := Finset.card_le_card hu
    rw [Nat.card_Icc] at ht
    have hk : (S.card:ℝ) + p ≤ q+1 := by exact_mod_cast (show S.card + p ≤ q+1 by omega)
    linarith only [hp.1,hq.2,hk]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs,Finset.card_empty,Nat.cast_zero]
    linarith

open scoped Classical in
def gridHit (a : ℝ) (N : ℕ) (p : ℝ × ℝ) :=
  (Finset.range N).filter fun j : ℕ => a + j ∈ Icc (p.1-2) p.2

theorem gridHit_size (a : ℝ) (N : ℕ) (p : ℝ × ℝ) (hp : p.1 ≤ p.2) :
    ((gridHit a N p).card:ℝ) ≤ p.2-p.1+3 := by
  exact (integer_grid_card (S:=gridHit a N p) (c:=a) (show p.1-2 ≤ p.2 by linarith)
    (fun _ hj => (Finset.mem_filter.mp hj).2)).trans_eq (by ring)

def avoidsBand (f : ℝ → ℝ) (r a : ℝ) :=
  ∀ u ∈ clockWindow a, ¬(Real.exp (-r) ≤ |f u| ∧ |f u| ≤ Real.exp r)

theorem window_cover {a r W : ℝ} (ha : 1 ≤ a) (N : ℕ) {f : ℝ → ℝ}
    {S : Finset (ℝ × ℝ)}
    (hs : ∀ u : ℝ, 1 ≤ u → Real.exp (-r) ≤ |f u| → |f u| ≤ Real.exp r →
      ∃ p ∈ S, u ∈ Icc p.1 p.2)
    (hw : ∀ p ∈ S, p.1 ≤ p.2 ∧ p.2-p.1 ≤ W) :
    ∃ J : Finset ℕ, (J.card:ℝ) ≤ S.card * (W+3) ∧ ∀ j < N, j ∉ J → avoidsBand f r (a+j) := by
  refine ⟨S.biUnion (gridHit a N),?_,?_⟩
  · apply le_trans (Nat.cast_le.mpr Finset.card_biUnion_le)
    rw [Nat.cast_sum]
    exact (Finset.sum_le_card_nsmul _ _ (W+3) (fun p hp =>
      (gridHit_size a N p (hw p hp).1).trans (by linarith [(hw p hp).2]))).trans_eq
        (by rw [nsmul_eq_mul])
  intro j hj hJ u hu hh
  have hu' := (clockWindow_bounds (by linarith : 0 ≤ a+j)).2 hu
  obtain ⟨p,hp,hv⟩ := hs u (by linarith [hu'.1]) hh.1 hh.2
  apply hJ
  exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hj, by constructor <;> linarith [hu'.1,hu'.2,hv.1,hv.2]⟩⟩

end KacChapterSeven
