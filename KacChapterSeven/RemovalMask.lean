import KacChapterSeven.AdvanceCost

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def earlyMask (m : Path) (M i : ℕ) (p : MarkIndex) : Prop :=
  Real.log M ≤ leadDistance m p.1 p.2 ∧ |(i:ℝ)-(p.1:ℝ)| ≤ leadDistance m p.1 p.2

open scoped Classical in
def earlyPairs (m : Path) (M N n i : ℕ) (w : MarkTable) :=
  (markRectangle N n).filter fun p => earlyMask m M i p ∧ flagAt p w = 1

theorem separated_count {G : Finset ℕ} {M : ℕ} (hm : 0 < M) (hs : SeparatedIndices G id M)
    {j : ℕ} {v : ℝ} (hv : 0 ≤ v) (hh : ∀ i ∈ G, |(i:ℝ)-j| ≤ v) :
    (G.card:ℝ) ≤ 2*v/M+1 := by
  have ha (i) (hi : i ∈ G) : j-⌊v⌋₊ ≤ i ∧ i ≤ j-⌊v⌋₊ + 2*⌊v⌋₊ := by
    obtain ⟨hl,hr⟩ := abs_le.mp (hh i hi)
    have h₁ : j-i ≤ ⌊v⌋₊ := by
      apply Nat.le_floor
      rcases le_total i j with h|h
      · rw [Nat.cast_sub h]; linarith
      rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]; exact hv
    have h₂ : i-j ≤ ⌊v⌋₊ := by
      apply Nat.le_floor
      rcases le_total j i with h|h
      · rw [Nat.cast_sub h]; linarith
      rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]; exact hv
    omega
  refine (Nat.cast_le.mpr (hs.interval hm ha)).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  refine add_le_add_left (Nat.cast_div_le.trans ?_) _
  push_cast
  gcongr
  exact Nat.floor_le hv

theorem earlyMask_count {G : Finset ℕ} {M : ℕ} (hm : 10^16 ≤ M) (hs : SeparatedIndices G id M)
    (hl : 2000 ≤ Real.log M) {m : Path} {p : MarkIndex}
    {S : Finset ℕ} (hu : S ⊆ G) (he : ∀ i ∈ S, earlyMask m M i p) :
    (S.card:ℝ)*768 ≤ leadWeight m (Real.log M) p := by
  have hv := Real.log_natCast_nonneg M
  by_cases hh : Real.log M ≤ leadDistance m p.1 p.2
  · rw [leadWeight,if_pos hh]
    have h := separated_count (j:=p.1) (G:=S) (by omega : 0 < M)
      (fun _ hi _ hj => hs _ (hu hi) _ (hu hj)) (hv.trans hh) (fun _ hi => (he _ hi).2)
    have hm' : (10000:ℝ) ≤ M := by exact_mod_cast (show 10000 ≤ M by omega)
    have hj : 2*leadDistance m p.1 p.2/M ≤ leadDistance m p.1 p.2/2000 := by
      rw [div_le_iff₀ (by linarith : (0:ℝ) < M)]
      linarith [mul_le_mul_of_nonneg_left hm' (hv.trans hh)]
    linarith
  have hz : S = ∅ := Finset.eq_empty_of_forall_notMem (fun i hi => hh (he i hi).1)
  simp only [hz,Finset.card_empty,Nat.cast_zero,zero_mul,leadWeight,if_neg hh,le_refl]

end KacChapterSeven
