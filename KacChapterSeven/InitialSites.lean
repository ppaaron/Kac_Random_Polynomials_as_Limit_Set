import KacChapterSeven.FlagCounts

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def layerSites (l : ℕ) (S : Finset ℕ) : Finset MarkIndex := S.image (Prod.mk l)

theorem layerSites_mem {l : ℕ} {S : Finset ℕ} {p : MarkIndex} :
    p ∈ layerSites l S ↔ p.1 = l ∧ p.2 ∈ S := by
  rcases p with ⟨a,b⟩
  simp [layerSites,Prod.ext_iff,and_comm,eq_comm]

theorem layerSites_mass (m : Path) (l : ℕ) (S : Finset ℕ) :
    flagMass m (layerSites l S) = (S.card:ℝ) / m l := by
  rw [flagMass,layerSites,Finset.sum_image (Function.Injective.injOn
    (show Function.Injective (Prod.mk l : ℕ → MarkIndex) from fun _ _ he => congrArg Prod.snd he))]
  simp [div_eq_mul_inv]

def initialSites (m : Path) (n l : ℕ) (v : ℝ) :=
  layerSites l ((Finset.range (n+1)).filter fun j : ℕ => (j:ℝ) ≤ m l*v)

theorem initialSites_mem {m : Path} {n l : ℕ} {v : ℝ} {p : MarkIndex} :
    p ∈ initialSites m n l v ↔ p.1 = l ∧ p.2 ≤ n ∧ (p.2:ℝ) ≤ m l*v := by
  simp only [initialSites,layerSites_mem,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]

theorem initialSites_mass {m : Path} (hm : ∀ i, 2 ≤ m i) (n l : ℕ) {v : ℝ}
    (hv : 0 ≤ v) : flagMass m (initialSites m n l v) ≤ v+1 := by
  have hi : 0 < m l := by linarith [hm l]
  have hs : ((Finset.range (n+1)).filter fun j : ℕ => (j:ℝ) ≤ m l*v) ⊆ Finset.range (⌊m l*v⌋₊+1) :=
    fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (Finset.mem_filter.mp hj).2))
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (Finset.card_le_card hs)
  rw [Finset.card_range,Nat.cast_add,Nat.cast_one] at hu
  rw [initialSites,layerSites_mass,div_le_iff₀ hi]
  linarith only [hu,hm l,Nat.floor_le (show 0 ≤ m l*v by positivity)]

def densityEvent (m : Path) (n : ℕ) (p : ℕ × ℕ) :=
  ⋃ k ∈ Finset.range (n+2), {w : MarkTable |
    (p.2:ℝ)^2*(k+1) ≤ (occupied (initialSites m n p.1 k) w).card}

theorem density_window (m : Path) (n : ℕ) (p : ℕ × ℕ) :
    FlagWindow p.1 (p.1+1) (densityEvent m n p) := by
  refine ⟨layerSites p.1 (Finset.range (n+1)),?_,?_⟩
  · intro x y h
    simp only [densityEvent,mem_iUnion,mem_setOf_eq]
    exact exists_congr fun k => exists_congr fun _ => by
      have hh : initialSites m n p.1 (k:ℝ) ⊆ layerSites p.1 (Finset.range (n+1)) := by
        intro i hi
        have hm := initialSites_mem.mp hi
        exact layerSites_mem.mpr ⟨hm.1,Finset.mem_range.mpr (Nat.lt_succ_of_le hm.2.1)⟩
      rw [occupied_eq (flagPattern_mono hh h)]
  intro i hi
  simp [(layerSites_mem.mp hi).1]

end KacChapterSeven
